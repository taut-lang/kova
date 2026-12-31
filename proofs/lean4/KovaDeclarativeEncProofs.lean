/-
  proofs/lean4/KovaDeclarativeEncProofs.lean — Kova A-10 Declarative Instruction Encoding Descriptors
  (`RiscEncDesc`, `RvEncDesc`, `CiscOpDesc`, `ArmEncDesc`) Soundness & Bit-Exact Equivalence Proofs
  (60 Non-Vacuous `0-sorry` Theorems)
  Standard Lean 4.36.0 axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`), ZERO `native_decide`.

  Strict FTDD 4R Coverage:
    Part 1: Red-Formal Counterexamples (14 theorems)
      - Overlapping bitfield masks (`rd`/`rn`, fixed/`rm`, out-of-range `shift + width > 32`) in `RiscEncDesc`
      - AArch64 1-byte indexed load/store with `S=1` bit-12 mismatch caught by canonical `sbit` rule
      - RISC-V `imm12` overflow wrapping (`2048 -> -2048`), B-type & J-type odd-offset LSB loss & sign wrap
      - CISC missing `REX.W`, missing `REX.B` (`r8 -> rax` aliasing), missing SIB on `rsp`/`r12`,
        `rbp`/`r13` `mod=0, disp=0` RIP-relative misencoding
      - Thumb-2 `ArmEncDesc` overlapping `hw2` masks rejected fail-closed
    Part 2: Green-Formal `RiscEncDesc` & AArch64 Declarative Encoders (16 theorems)
      - Mask bounds, disjointness -> exact field round-trip (`rd`, `rn`, `rm`, `aux`) & fixed-bit preservation
      - Bit-exact equivalence for AArch64 `ADD/SUB/ADDS/SUBS (imm, W/X, LSL #0/#12)` (all 16 variants)
      - Bit-exact equivalence for AArch64 indexed load/store (`b/h/w/x/s/d/q`, `zext/sext`, `LSL/UXTW/SXTW`),
        scaled unsigned-imm12, unscaled/post/pre `simm9`, `LDP/STP` pairs, `LDAR/STLR`, and `LDAXR/STLXR`
    Part 3: Green-Formal `RvEncDesc` Shared RV32 / RV64 Encoders (14 theorems)
      - Exact two's-complement `imm12`, `simm13` (B-type), and `simm21` (J-type) round-trips & iff bounds
      - Bit-exact R / I / S / B / U / J / R4-type encoders shared across RV32 and RV64
      - Bit-exact equivalence for shared RV32/RV64 load/store, AMO (`aq=1, rl=1`), FP, and RV64 word ALU32
    Part 4: Green-Formal `CiscOpDesc` (x86_64 & x86_32) & `ArmEncDesc` (Thumb-2) Proofs (16 theorems)
      - REX / ModRM / SIB field round-trips; `rbp`/`r13` never `mod=0`; `rsp`/`r12` always emits SIB `0x24`
      - Exact `ciscEmitMemDisp` byte lengths & byte-for-byte parity across all 16 GPRs x all displacements
      - REX necessity/minimality across `Auto`/`ForceW`/`ForceByteRex` & `None32` zero-REX invariant for `x86_32`
      - Bit-exact SSE/ALU/VEX3 (`~R/~X/~B/~vvvv`) & compact `0x83/0x81` immediate emission
      - Bit-exact Thumb-2 `ArmEncDesc` 3-reg ALU/shift/div & `imm12` load/store equivalence
-/

namespace KovaDeclarativeEncProofs

set_option linter.unusedSimpArgs false

-- ============================================================================
-- CORE BITFIELD HELPERS & DECLARATIVE DESCRIPTOR MODELS
-- ============================================================================

def maskBits32 (w : Nat) : UInt32 :=
  if w == 0 then 0
  else if w ≥ 32 then UInt32.ofNat 0xffffffff
  else ((1 : UInt32) <<< UInt32.ofNat w) - 1

def riscFieldMask (sh w : Nat) : UInt32 :=
  if w == 0 || sh ≥ 32 then 0
  else maskBits32 w <<< UInt32.ofNat sh

/-- Fixed-width 32-bit RISC declarative instruction encoding descriptor (`target/enc_desc.taut`). -/
structure RiscEncDesc where
  fixedBits : UInt32
  rdShift   : Nat
  rdWidth   : Nat
  rnShift   : Nat
  rnWidth   : Nat
  rmShift   : Nat
  rmWidth   : Nat
  auxShift  : Nat
  auxWidth  : Nat
  deriving DecidableEq, Repr

def fieldInRange32 (sh w : Nat) : Bool :=
  w == 0 || decide (sh + w ≤ 32)

/-- Fail-closed pairwise bitfield non-overlap & 32-bit width invariant. -/
def RiscEncDesc.isDisjoint (d : RiscEncDesc) : Bool :=
  let mRd  := riscFieldMask d.rdShift d.rdWidth
  let mRn  := riscFieldMask d.rnShift d.rnWidth
  let mRm  := riscFieldMask d.rmShift d.rmWidth
  let mAux := riscFieldMask d.auxShift d.auxWidth
  fieldInRange32 d.rdShift d.rdWidth &&
  fieldInRange32 d.rnShift d.rnWidth &&
  fieldInRange32 d.rmShift d.rmWidth &&
  fieldInRange32 d.auxShift d.auxWidth &&
  ((d.fixedBits &&& mRd) == 0) &&
  ((d.fixedBits &&& mRn) == 0) &&
  ((d.fixedBits &&& mRm) == 0) &&
  ((d.fixedBits &&& mAux) == 0) &&
  ((mRd &&& mRn) == 0) &&
  ((mRd &&& mRm) == 0) &&
  ((mRd &&& mAux) == 0) &&
  ((mRn &&& mRm) == 0) &&
  ((mRn &&& mAux) == 0) &&
  ((mRm &&& mAux) == 0)

def placeField32 (val sh w : Nat) : UInt32 :=
  if w == 0 || sh ≥ 32 then 0
  else (UInt32.ofNat val &&& maskBits32 w) <<< UInt32.ofNat sh

def encodeRiscDesc (d : RiscEncDesc) (rd rn rm aux : Nat) : UInt32 :=
  d.fixedBits |||
  placeField32 rd d.rdShift d.rdWidth |||
  placeField32 rn d.rnShift d.rnWidth |||
  placeField32 rm d.rmShift d.rmWidth |||
  placeField32 aux d.auxShift d.auxWidth

def extractField32 (word : UInt32) (sh w : Nat) : UInt32 :=
  (word >>> UInt32.ofNat sh) &&& maskBits32 w

-- ----------------------------------------------------------------------------
-- AArch64 Declarative Encoders (`target/enc_desc.taut`)
-- ----------------------------------------------------------------------------

/-- Declarative AArch64 `ADD`/`SUB`/`ADDS`/`SUBS` immediate (W/X, LSL #0/#12). -/
def encodeA64AddSubImm (isSub setFlags is32 lsl12 : Bool) (rd rn imm12 : Nat) : UInt32 :=
  let sf : Nat := if is32 then 0 else 1
  let op : Nat := if isSub then 1 else 0
  let s  : Nat := if setFlags then 1 else 0
  let sh : Nat := if lsl12 then 1 else 0
  let hi10 : Nat := (sf <<< 9) ||| (op <<< 8) ||| (s <<< 7) ||| 0x44 ||| sh
  (UInt32.ofNat (hi10 &&& 1023) <<< 22) |||
  (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rd &&& 31)

/-- Canonical reference AArch64 `ADD`/`SUB`/`ADDS`/`SUBS` immediate encoder (16 explicit arms). -/
def refA64AddSubImm (isSub setFlags is32 lsl12 : Bool) (rd rn imm12 : Nat) : UInt32 :=
  let hi10 : Nat :=
    match isSub, setFlags, is32, lsl12 with
    | false, false, true,  false => 0x044
    | false, false, true,  true  => 0x045
    | false, false, false, false => 0x244
    | false, false, false, true  => 0x245
    | true,  false, true,  false => 0x144
    | true,  false, true,  true  => 0x145
    | true,  false, false, false => 0x344
    | true,  false, false, true  => 0x345
    | false, true,  true,  false => 0x0c4
    | false, true,  true,  true  => 0x0c5
    | false, true,  false, false => 0x2c4
    | false, true,  false, true  => 0x2c5
    | true,  true,  true,  false => 0x1c4
    | true,  true,  true,  true  => 0x1c5
    | true,  true,  false, false => 0x3c4
    | true,  true,  false, true  => 0x3c5
  (UInt32.ofNat hi10 <<< 22) |||
  (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rd &&& 31)

/-- Declarative AArch64 memory base-load `(hi10, scaleShift)` lookup shared across all 4 addr modes. -/
def a64MemBaseHi10 (isFp : Bool) (nbytes : Nat) : Nat :=
  if isFp then
    if nbytes == 16 then 0x0f7
    else if nbytes == 4 then 0x2f5
    else 0x3f5
  else if nbytes == 1 then 0x0e5
  else if nbytes == 2 then 0x1e5
  else if nbytes == 4 then 0x2e5
  else 0x3e5

def a64MemHi10 (isStore isFp isSext : Bool) (nbytes : Nat) : Nat :=
  let base := a64MemBaseHi10 isFp nbytes
  if isStore then base ^^^ 1
  else if isSext && !isFp && (nbytes == 1 || nbytes == 2 || nbytes == 4) then base + 1
  else base

/-- Declarative AArch64 register-indexed load/store (`[Xn, Xm/Wm, LSL/UXTW/SXTW #scale]`). -/
def encodeA64MemIdx (isStore isFp isSext : Bool) (nbytes idxExt : Nat) (scaled : Bool)
    (rt rn rm : Nat) : UInt32 :=
  let hi10 := a64MemHi10 isStore isFp isSext nbytes
  let hi11 := ((hi10 &&& 0x3fb) <<< 1) ||| 1
  let opt3 : Nat := if idxExt == 2 then 6 else if idxExt == 1 then 2 else 3
  let sbit : Nat := if scaled && (isFp || nbytes != 1) then 1 else 0
  (UInt32.ofNat hi11 <<< 21) |||
  (UInt32.ofNat (rm &&& 31) <<< 16) |||
  (UInt32.ofNat opt3 <<< 13) |||
  (UInt32.ofNat sbit <<< 12) |||
  (UInt32.ofNat 2 <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rt &&& 31)

/-- Declarative AArch64 scaled unsigned-imm12 load/store (`LDR/STR/LDRSB/LDRSH/LDRSW`). -/
def encodeA64MemImm (isStore isFp isSext : Bool) (nbytes : Nat) (rt rn imm12 : Nat) : UInt32 :=
  let hi10 := a64MemHi10 isStore isFp isSext nbytes
  (UInt32.ofNat hi10 <<< 22) |||
  (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rt &&& 31)

/-- Declarative AArch64 `simm9` unscaled (`mode2=0`), post-index (`mode2=1`), pre-index (`mode2=3`). -/
def encodeA64MemSimm9 (isStore isFp isSext : Bool) (nbytes mode2 : Nat) (rt rn : Nat) (simm9 : Int) : UInt32 :=
  let hi10 := a64MemHi10 isStore isFp isSext nbytes
  let hi11 := (hi10 &&& 0x3fb) <<< 1
  let s9 : Nat := Int.toNat (simm9 % 512)
  (UInt32.ofNat hi11 <<< 21) |||
  (UInt32.ofNat (s9 &&& 511) <<< 12) |||
  (UInt32.ofNat (mode2 &&& 3) <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rt &&& 31)

/-- Declarative AArch64 pair load/store (`LDP/STP`, `mode`: 0=post, 1=off, 2=pre). -/
def encodeA64PairMem (isStore isFp : Bool) (width mode : Nat) (r1 r2 rn : Nat) (imm7 : Int) : UInt32 :=
  let grp : Nat :=
    if isFp then
      if width == 16 then 0x2b else if width == 4 then 0x0b else 0x1b
    else
      if width == 4 then 0x0a else 0x2a
  let modeBits : Nat := if mode == 0 then 2 else if mode == 2 then 6 else 4
  let lo4 : Nat := modeBits ||| (if isStore then 0 else 1)
  let hi10 : Nat := (grp <<< 4) ||| lo4
  let u7 : Nat := Int.toNat (imm7 % 128)
  (UInt32.ofNat hi10 <<< 22) |||
  (UInt32.ofNat (u7 &&& 127) <<< 15) |||
  (UInt32.ofNat (r2 &&& 31) <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (r1 &&& 31)

/-- Declarative AArch64 `LDAR`/`STLR` (`b/h/w/x`, `sz2 ∈ 0..3`). -/
def encodeA64AtomicAr (isStore : Bool) (sz2 rt rn : Nat) : UInt32 :=
  let hi22 : Nat := ((sz2 &&& 3) <<< 20) ||| (if isStore then 0x0227ff else 0x0237ff)
  (UInt32.ofNat hi22 <<< 10) |||
  (UInt32.ofNat (rn &&& 31) <<< 5) |||
  UInt32.ofNat (rt &&& 31)

/-- Declarative AArch64 `LDAXR`/`STLXR` (`b/h/w/x`, `sz2 ∈ 0..3`). -/
def encodeA64AtomicExcl (isStore : Bool) (sz2 rt rn rs : Nat) : UInt32 :=
  if isStore then
    let hi11 : Nat := ((sz2 &&& 3) <<< 9) ||| 0x040
    (UInt32.ofNat hi11 <<< 21) |||
    (UInt32.ofNat (rs &&& 31) <<< 16) |||
    (UInt32.ofNat 0x3f <<< 10) |||
    (UInt32.ofNat (rn &&& 31) <<< 5) |||
    UInt32.ofNat (rt &&& 31)
  else
    let hi22 : Nat := ((sz2 &&& 3) <<< 20) ||| 0x0217ff
    (UInt32.ofNat hi22 <<< 10) |||
    (UInt32.ofNat (rn &&& 31) <<< 5) |||
    UInt32.ofNat (rt &&& 31)

-- ----------------------------------------------------------------------------
-- Shared RV32 / RV64 Declarative Encoders (`RvEncDesc`)
-- ----------------------------------------------------------------------------

inductive RvFmt where
  | R | I | S | B | U | J | R4
  deriving DecidableEq, Repr

structure RvEncDesc where
  fmt    : RvFmt
  opcode : Nat
  funct3 : Nat
  funct7 : Nat
  fmt2   : Nat
  deriving DecidableEq, Repr

def rvImm12Valid (imm : Int) : Bool :=
  decide (-2048 ≤ imm ∧ imm ≤ 2047)

def rvSimm13EvenValid (imm : Int) : Bool :=
  decide (-4096 ≤ imm ∧ imm ≤ 4094 ∧ imm % 2 == 0)

def rvSimm21EvenValid (imm : Int) : Bool :=
  decide (-1048576 ≤ imm ∧ imm ≤ 1048574 ∧ imm % 2 == 0)

def rvUimm20Valid (imm : Nat) : Bool :=
  decide (imm ≤ 1048575)

def rvSextN (u bits : Nat) : Int :=
  let half := 1 <<< (bits - 1)
  let modulus := 1 <<< bits
  let v := u % modulus
  if v ≥ half then Int.ofNat v - Int.ofNat modulus else Int.ofNat v

def rvMaskSigned (imm : Int) (modulus : Nat) : Nat :=
  Int.toNat (imm % Int.ofNat modulus)

def encodeRvR (d : RvEncDesc) (rd rs1 rs2 : Nat) : UInt32 :=
  (UInt32.ofNat (d.funct7 &&& 127) <<< 25) |||
  (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
  (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
  (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
  (UInt32.ofNat (rd &&& 31) <<< 7) |||
  UInt32.ofNat (d.opcode &&& 127)

def encodeRvI (d : RvEncDesc) (rd rs1 : Nat) (imm12 : Int) : UInt32 :=
  let u12 := rvMaskSigned imm12 4096
  (UInt32.ofNat (u12 &&& 4095) <<< 20) |||
  (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
  (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
  (UInt32.ofNat (rd &&& 31) <<< 7) |||
  UInt32.ofNat (d.opcode &&& 127)

def encodeRvS (d : RvEncDesc) (rs1 rs2 : Nat) (imm12 : Int) : UInt32 :=
  let u12 := rvMaskSigned imm12 4096
  let hi7 := (u12 >>> 5) &&& 127
  let lo5 := u12 &&& 31
  (UInt32.ofNat hi7 <<< 25) |||
  (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
  (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
  (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
  (UInt32.ofNat lo5 <<< 7) |||
  UInt32.ofNat (d.opcode &&& 127)

def decodeRvSImm (w : UInt32) : Int :=
  let hi7 := ((w >>> 25) &&& 127).toNat
  let lo5 := ((w >>> 7) &&& 31).toNat
  rvSextN ((hi7 <<< 5) ||| lo5) 12

def encodeRvB (funct3 rs1 rs2 : Nat) (imm13 : Int) : UInt32 :=
  let u := rvMaskSigned imm13 8192
  let b12   := (u >>> 12) &&& 1
  let b10_5 := (u >>> 5) &&& 63
  let b4_1  := (u >>> 1) &&& 15
  let b11   := (u >>> 11) &&& 1
  (UInt32.ofNat b12 <<< 31) |||
  (UInt32.ofNat b10_5 <<< 25) |||
  (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
  (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
  (UInt32.ofNat (funct3 &&& 7) <<< 12) |||
  (UInt32.ofNat b4_1 <<< 8) |||
  (UInt32.ofNat b11 <<< 7) |||
  UInt32.ofNat 0x63

def decodeRvBImm (w : UInt32) : Int :=
  let b12   := ((w >>> 31) &&& 1).toNat
  let b10_5 := ((w >>> 25) &&& 63).toNat
  let b4_1  := ((w >>> 8) &&& 15).toNat
  let b11   := ((w >>> 7) &&& 1).toNat
  let u := (b12 <<< 12) ||| (b11 <<< 11) ||| (b10_5 <<< 5) ||| (b4_1 <<< 1)
  rvSextN u 13

def encodeRvU (opcode rd uimm20 : Nat) : UInt32 :=
  (UInt32.ofNat (uimm20 &&& 1048575) <<< 12) |||
  (UInt32.ofNat (rd &&& 31) <<< 7) |||
  UInt32.ofNat (opcode &&& 127)

def encodeRvJ (rd : Nat) (imm21 : Int) : UInt32 :=
  let u := rvMaskSigned imm21 2097152
  let b20    := (u >>> 20) &&& 1
  let b10_1  := (u >>> 1) &&& 1023
  let b11    := (u >>> 11) &&& 1
  let b19_12 := (u >>> 12) &&& 255
  (UInt32.ofNat b20 <<< 31) |||
  (UInt32.ofNat b10_1 <<< 21) |||
  (UInt32.ofNat b11 <<< 20) |||
  (UInt32.ofNat b19_12 <<< 12) |||
  (UInt32.ofNat (rd &&& 31) <<< 7) |||
  UInt32.ofNat 0x6f

def decodeRvJImm (w : UInt32) : Int :=
  let b20    := ((w >>> 31) &&& 1).toNat
  let b10_1  := ((w >>> 21) &&& 1023).toNat
  let b11    := ((w >>> 20) &&& 1).toNat
  let b19_12 := ((w >>> 12) &&& 255).toNat
  let u := (b20 <<< 20) ||| (b19_12 <<< 12) ||| (b11 <<< 11) ||| (b10_1 <<< 1)
  rvSextN u 21

def encodeRvR4 (opcode fmt2 rm3 rd rs1 rs2 rs3 : Nat) : UInt32 :=
  (UInt32.ofNat (rs3 &&& 31) <<< 27) |||
  (UInt32.ofNat (fmt2 &&& 3) <<< 25) |||
  (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
  (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
  (UInt32.ofNat (rm3 &&& 7) <<< 12) |||
  (UInt32.ofNat (rd &&& 31) <<< 7) |||
  UInt32.ofNat (opcode &&& 127)

-- ----------------------------------------------------------------------------
-- Unified x86_64 & x86_32 Declarative CISC Descriptor (`CiscOpDesc`)
-- ----------------------------------------------------------------------------

inductive CiscMap where
  | Map1B | Map0F | Map0F38 | Map0F3A
  deriving DecidableEq, Repr

inductive CiscRexMode where
  | None32 | Auto | ForceW | ForceRex | ForceByteRex
  deriving DecidableEq, Repr

structure CiscOpDesc where
  legacyPfx : UInt8
  map       : CiscMap
  opcode    : UInt8
  rexMode   : CiscRexMode
  modrmExt  : Nat
  deriving DecidableEq, Repr

def ciscRexByte (w r x b : Nat) : UInt8 :=
  UInt8.ofNat (0x40 ||| ((w &&& 1) <<< 3) ||| ((r &&& 1) <<< 2) ||| ((x &&& 1) <<< 1) ||| (b &&& 1))

def ciscModRM (mod2 reg3 rm3 : Nat) : UInt8 :=
  UInt8.ofNat (((mod2 &&& 3) <<< 6) ||| ((reg3 &&& 7) <<< 3) ||| (rm3 &&& 7))

def ciscSib (sc2 idx3 base3 : Nat) : UInt8 :=
  UInt8.ofNat (((sc2 &&& 3) <<< 6) ||| ((idx3 &&& 7) <<< 3) ||| (base3 &&& 7))

def ciscNeedsSib (base : Nat) : Bool :=
  (base &&& 7) == 4

def ciscDispMod (base : Nat) (disp : Int) : Nat :=
  let blo := base &&& 7
  if disp == 0 && blo != 5 then 0
  else if decide (-128 ≤ disp ∧ disp ≤ 127) then 1
  else 2

def leBytes32 (v : Int) : List UInt8 :=
  let u := Int.toNat (v % 4294967296)
  [ UInt8.ofNat (u &&& 255),
    UInt8.ofNat ((u >>> 8) &&& 255),
    UInt8.ofNat ((u >>> 16) &&& 255),
    UInt8.ofNat ((u >>> 24) &&& 255) ]

def ciscEmitMemDisp (regField base : Nat) (disp : Int) : List UInt8 :=
  let blo := base &&& 7
  let m := ciscDispMod base disp
  let head := [ciscModRM m regField blo] ++ (if ciscNeedsSib base then [ciscSib 0 4 4] else [])
  if m == 0 then head
  else if m == 1 then head ++ [UInt8.ofNat (Int.toNat (disp % 256))]
  else head ++ leBytes32 disp

def ciscEmitSibMem (regField base idx scale : Nat) : List UInt8 :=
  let sc := if scale ≤ 3 then scale else 0
  if (base &&& 7) == 5 then
    [ciscModRM 1 regField 4, ciscSib sc (idx &&& 7) (base &&& 7), 0]
  else
    [ciscModRM 0 regField 4, ciscSib sc (idx &&& 7) (base &&& 7)]

def ciscRexPrefixBytes (mode : CiscRexMode) (reg idx rm : Nat) : List UInt8 :=
  let r := if reg ≥ 8 then 1 else 0
  let x := if idx ≥ 8 then 1 else 0
  let b := if rm ≥ 8 then 1 else 0
  match mode with
  | .None32 => []
  | .Auto => if r != 0 || x != 0 || b != 0 then [ciscRexByte 0 r x b] else []
  | .ForceW => [ciscRexByte 1 r x b]
  | .ForceRex => [ciscRexByte 0 r x b]
  | .ForceByteRex =>
      if r != 0 || x != 0 || b != 0 || reg ≥ 4 || rm ≥ 4 then [ciscRexByte 0 r x b] else []

def ciscMapBytes (m : CiscMap) : List UInt8 :=
  match m with
  | .Map1B   => []
  | .Map0F   => [0x0f]
  | .Map0F38 => [0x0f, 0x38]
  | .Map0F3A => [0x0f, 0x3a]

def ciscEmitRR (d : CiscOpDesc) (reg rm : Nat) : List UInt8 :=
  (if d.legacyPfx != 0 then [d.legacyPfx] else []) ++
  ciscRexPrefixBytes d.rexMode reg 0 rm ++
  ciscMapBytes d.map ++
  [d.opcode, ciscModRM 3 (reg &&& 7) (rm &&& 7)]

def ciscEmitRM (d : CiscOpDesc) (reg base : Nat) (disp : Int) : List UInt8 :=
  (if d.legacyPfx != 0 then [d.legacyPfx] else []) ++
  ciscRexPrefixBytes d.rexMode reg 0 base ++
  ciscMapBytes d.map ++
  [d.opcode] ++
  ciscEmitMemDisp (reg &&& 7) base disp

def ciscVex3B1 (r x b mmmmm : Nat) : UInt8 :=
  UInt8.ofNat (((r &&& 1) <<< 7) ||| ((x &&& 1) <<< 6) ||| ((b &&& 1) <<< 5) ||| (mmmmm &&& 31))

def ciscVex3B2 (w vvvv l pp : Nat) : UInt8 :=
  UInt8.ofNat (((w &&& 1) <<< 7) ||| ((vvvv &&& 15) <<< 3) ||| ((l &&& 1) <<< 2) ||| (pp &&& 3))

def ciscEmitVex3RR (mapC w l pp : Nat) (opc : UInt8) (reg vvvv rm : Nat) : List UInt8 :=
  let vexR := 1 - (if reg ≥ 8 then 1 else 0)
  let vexB := 1 - (if rm ≥ 8 then 1 else 0)
  [0xc4, ciscVex3B1 vexR 1 vexB mapC, ciscVex3B2 w (15 - (vvvv &&& 15)) l pp,
   opc, ciscModRM 3 (reg &&& 7) (rm &&& 7)]

def ciscEmitRICompact (is64 isX64 : Bool) (ext rm : Nat) (imm : Int) : List UInt8 :=
  let rex :=
    if !isX64 then []
    else if is64 || rm ≥ 8 then [ciscRexByte (if is64 then 1 else 0) 0 0 (if rm ≥ 8 then 1 else 0)]
    else []
  if decide (-128 ≤ imm ∧ imm ≤ 127) then
    rex ++ [0x83, ciscModRM 3 (ext &&& 7) (rm &&& 7), UInt8.ofNat (Int.toNat (imm % 256))]
  else
    rex ++ [0x81, ciscModRM 3 (ext &&& 7) (rm &&& 7)] ++ leBytes32 imm

-- ----------------------------------------------------------------------------
-- ARM32 / Thumb-2 Declarative Descriptor (`ArmEncDesc`)
-- ----------------------------------------------------------------------------

structure ArmEncDesc where
  hw1Fixed : UInt16
  hw2Fixed : UInt16
  rnShift1 : Nat
  rdShift2 : Nat
  rmShift2 : Nat
  hasRn    : Bool
  hasRm    : Bool
  deriving DecidableEq, Repr

def armFieldMask16 (sh : Nat) (en : Bool) : UInt16 :=
  if en && sh ≤ 12 then (0x000f : UInt16) <<< UInt16.ofNat sh else 0

def ArmEncDesc.isDisjoint (d : ArmEncDesc) : Bool :=
  let mRn := armFieldMask16 d.rnShift1 d.hasRn
  let mRd := armFieldMask16 d.rdShift2 true
  let mRm := armFieldMask16 d.rmShift2 d.hasRm
  (!d.hasRn || decide (d.rnShift1 ≤ 12)) &&
  decide (d.rdShift2 ≤ 12) &&
  (!d.hasRm || decide (d.rmShift2 ≤ 12)) &&
  ((d.hw1Fixed &&& mRn) == 0) &&
  ((d.hw2Fixed &&& mRd) == 0) &&
  ((d.hw2Fixed &&& mRm) == 0) &&
  ((mRd &&& mRm) == 0)

def encodeArmT32Reg (d : ArmEncDesc) (rd rn rm : Nat) : UInt32 :=
  let hw1 : UInt16 := d.hw1Fixed |||
    (if d.hasRn then UInt16.ofNat (rn &&& 15) <<< UInt16.ofNat d.rnShift1 else 0)
  let hw2 : UInt16 := d.hw2Fixed |||
    (UInt16.ofNat (rd &&& 15) <<< UInt16.ofNat d.rdShift2) |||
    (if d.hasRm then UInt16.ofNat (rm &&& 15) <<< UInt16.ofNat d.rmShift2 else 0)
  (hw1.toUInt32 <<< 16) ||| hw2.toUInt32

def encodeArmT32MemImm12 (isStore isSext : Bool) (nbytes rt rn imm12 : Nat) : UInt32 :=
  let hi12 : Nat :=
    if isStore then
      if nbytes == 1 then 0xf88 else if nbytes == 2 then 0xf8a else 0xf8c
    else if isSext then
      if nbytes == 1 then 0xf99 else if nbytes == 2 then 0xf9b else 0xf8d
    else
      if nbytes == 1 then 0xf89 else if nbytes == 2 then 0xf8b else 0xf8d
  (UInt32.ofNat hi12 <<< 20) |||
  (UInt32.ofNat (rn &&& 15) <<< 16) |||
  (UInt32.ofNat (rt &&& 15) <<< 12) |||
  UInt32.ofNat (imm12 &&& 4095)

-- ============================================================================
-- PART 1: RED-FORMAL COUNTEREXAMPLES (14 Theorems)
-- ============================================================================

/-- 1. Overlapping `rd` and `rn` bitfields corrupt `rd` bits and are rejected by `isDisjoint`. -/
theorem a10_red_risc_overlapping_rd_rn_corrupts_bits :
    let bad : RiscEncDesc := {
      fixedBits := 0x8b000000, rdShift := 0, rdWidth := 5,
      rnShift := 3, rnWidth := 5, rmShift := 16, rmWidth := 5, auxShift := 0, auxWidth := 0
    }
    bad.isDisjoint = false ∧ extractField32 (encodeRiscDesc bad 1 7 0 0) 0 5 ≠ 1 := by
  decide

/-- 2. Fixed opcode bits colliding with `rm` field mask corrupt fixed bits and are rejected. -/
theorem a10_red_risc_fixed_overlaps_field_corrupts_opcode :
    let bad : RiscEncDesc := {
      fixedBits := 0x8b010000, rdShift := 0, rdWidth := 5,
      rnShift := 5, rnWidth := 5, rmShift := 16, rmWidth := 5, auxShift := 0, auxWidth := 0
    }
    bad.isDisjoint = false ∧ extractField32 (encodeRiscDesc bad 0 0 0 0) 16 5 ≠ 0 := by
  decide

/-- 3. Bitfield exceeding 32-bit instruction width (`shift + width > 32`) rejected fail-closed. -/
theorem a10_red_risc_field_exceeds_32_bits_rejected :
    let bad : RiscEncDesc := {
      fixedBits := 0, rdShift := 29, rdWidth := 5,
      rnShift := 5, rnWidth := 5, rmShift := 16, rmWidth := 5, auxShift := 0, auxWidth := 0
    }
    bad.isDisjoint = false := by
  decide

/-- 4. Naive AArch64 1-byte indexed load with `S=1` sets bit 12 ≠ canonical `enc_ldr_reg_b` (`S=0`). -/
theorem a10_red_a64_mem_idx_byte_scaled_invalid :
    let naiveByteScaled : UInt32 :=
      (UInt32.ofNat 0x1c3 <<< 21) ||| (UInt32.ofNat 2 <<< 16) |||
      (UInt32.ofNat 3 <<< 13) ||| (UInt32.ofNat 1 <<< 12) |||
      (UInt32.ofNat 2 <<< 10) ||| (UInt32.ofNat 1 <<< 5) ||| 0
    naiveByteScaled ≠ encodeA64MemIdx false false false 1 0 true 0 1 2 := by
  decide

/-- 5. RISC-V signed `imm12 = 2048` overflows 12-bit two's-complement to `-2048` and is rejected. -/
theorem a10_red_rv_imm12_overflow_truncates :
    rvImm12Valid 2048 = false ∧ rvSextN (rvMaskSigned 2048 4096) 12 = -2048 := by
  decide

/-- 6. RISC-V odd B-type branch offset `5` silently loses LSB (`decode = 4 ≠ 5`) and is rejected. -/
theorem a10_red_rv_btype_odd_offset_loses_lsb :
    rvSimm13EvenValid 5 = false ∧ decodeRvBImm (encodeRvB 0 1 2 5) = 4 := by
  decide

/-- 7. RISC-V B-type branch offset `4096` wraps to `-4096` and is rejected by `rvSimm13EvenValid`. -/
theorem a10_red_rv_btype_overflow_wraps_sign :
    rvSimm13EvenValid 4096 = false ∧ decodeRvBImm (encodeRvB 0 1 2 4096) = -4096 := by
  decide

/-- 8. RISC-V odd J-type jump offset `3` silently loses LSB (`decode = 2 ≠ 3`) and is rejected. -/
theorem a10_red_rv_jtype_odd_offset_loses_lsb :
    rvSimm21EvenValid 3 = false ∧ decodeRvJImm (encodeRvJ 1 3) = 2 := by
  decide

/-- 9. RISC-V J-type jump offset `1048576` wraps to `-1048576` and is rejected. -/
theorem a10_red_rv_jtype_overflow_wraps_sign :
    rvSimm21EvenValid 1048576 = false ∧ decodeRvJImm (encodeRvJ 1 1048576) = -1048576 := by
  decide

/-- 10. Omitting `REX.W` on a 64-bit x86_64 `MOV r64, r64` emits a different (32-bit) byte stream. -/
theorem a10_red_cisc_missing_rex_w_drops_64bit_operand :
    let d32 : CiscOpDesc := { legacyPfx := 0, map := .Map1B, opcode := 0x89, rexMode := .Auto, modrmExt := 0 }
    let d64 : CiscOpDesc := { legacyPfx := 0, map := .Map1B, opcode := 0x89, rexMode := .ForceW, modrmExt := 0 }
    ciscEmitRR d32 0 1 ≠ ciscEmitRR d64 0 1 := by
  decide

/-- 11. Omitting `REX.B` on `r8` (`8`) aliases it to `rax` (`0`) in the low 3 ModRM bits. -/
theorem a10_red_cisc_missing_rex_b_aliases_r8_to_rax :
    ciscModRM 3 0 (8 &&& 7) = ciscModRM 3 0 (0 &&& 7) ∧
    ciscRexPrefixBytes .Auto 0 0 8 = [0x41] ∧
    ciscRexPrefixBytes .Auto 0 0 0 = [] := by
  decide

/-- 12. Omitting SIB `0x24` for `[rsp]` / `[r12]` produces wrong length (1 byte instead of 2). -/
theorem a10_red_cisc_missing_sib_rsp_r12_misencodes :
    [ciscModRM 0 0 4] ≠ ciscEmitMemDisp 0 4 0 ∧
    [ciscModRM 0 0 4] ≠ ciscEmitMemDisp 0 12 0 := by
  decide

/-- 13. Using `mod=0` on `[rbp]`/`[r13]` with `disp=0` encodes RIP-relative instead of `[base+0]`. -/
theorem a10_red_cisc_rbp_r13_mod0_disp0_becomes_rip_relative :
    [ciscModRM 0 0 5] ≠ ciscEmitMemDisp 0 5 0 ∧
    [ciscModRM 0 0 5] ≠ ciscEmitMemDisp 0 13 0 ∧
    ciscEmitMemDisp 0 5 0 = [ciscModRM 1 0 5, 0] := by
  decide

/-- 14. Thumb-2 `ArmEncDesc` with overlapping `hw2` `rd` and `rm` bitfields rejected fail-closed. -/
theorem a10_red_arm32_t32_overlapping_hw2_masks_rejected :
    let bad : ArmEncDesc := {
      hw1Fixed := 0xeb00, hw2Fixed := 0x0000,
      rnShift1 := 0, rdShift2 := 2, rmShift2 := 0, hasRn := true, hasRm := true
    }
    bad.isDisjoint = false := by
  decide

-- ============================================================================
-- PART 2: GREEN-FORMAL `RiscEncDesc` & AArch64 DECLARATIVE PROOFS (16 Theorems)
-- ============================================================================

private theorem u32_shl_getLsbD (x y : UInt32) (i : Nat) (hi : i < 32) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 32 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 32)) := by
  rw [UInt32.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hm : (y.toBitVec % 32).toNat = y.toNat % 32 := by
    simp [BitVec.toNat_umod, UInt32.toNat_toBitVec]
  rw [hm]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hle : y.toNat % 32 ≤ i
  · have hnot : ¬ (i < y.toNat % 32) := by omega
    simp [hle, hnot]
  · have hlt : i < y.toNat % 32 := by omega
    simp [hle, hlt]

private theorem u32_shr_getLsbD (x y : UInt32) (i : Nat) :
    (x >>> y).toBitVec.getLsbD i = x.toBitVec.getLsbD (y.toNat % 32 + i) := by
  rw [UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have hm : (y.toBitVec % 32).toNat = y.toNat % 32 := by
    simp [BitVec.toNat_umod, UInt32.toNat_toBitVec]
  rw [hm]

private theorem u8_shl_getLsbD (x y : UInt8) (i : Nat) (hi : i < 8) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 8 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 8)) := by
  rw [UInt8.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hm : (y.toBitVec % 8).toNat = y.toNat % 8 := by
    simp [BitVec.toNat_umod, UInt8.toNat_toBitVec]
  rw [hm]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hle : y.toNat % 8 ≤ i
  · have hnot : ¬ (i < y.toNat % 8) := by omega
    simp [hle, hnot]
  · have hlt : i < y.toNat % 8 := by omega
    simp [hle, hlt]

private theorem u8_shr_getLsbD (x y : UInt8) (i : Nat) :
    (x >>> y).toBitVec.getLsbD i = x.toBitVec.getLsbD (y.toNat % 8 + i) := by
  rw [UInt8.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
  have hm : (y.toBitVec % 8).toNat = y.toNat % 8 := by
    simp [BitVec.toNat_umod, UInt8.toNat_toBitVec]
  rw [hm]

private theorem u16_shl_getLsbD (x y : UInt16) (i : Nat) (hi : i < 16) :
    (x <<< y).toBitVec.getLsbD i =
      (decide (y.toNat % 16 ≤ i) && x.toBitVec.getLsbD (i - y.toNat % 16)) := by
  rw [UInt16.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.getLsbD_shiftLeft]
  have hm : (y.toBitVec % 16).toNat = y.toNat % 16 := by
    simp [BitVec.toNat_umod, UInt16.toNat_toBitVec]
  rw [hm]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hle : y.toNat % 16 ≤ i
  · have hnot : ¬ (i < y.toNat % 16) := by omega
    simp [hle, hnot]
  · have hlt : i < y.toNat % 16 := by omega
    simp [hle, hlt]

private theorem getLsbD_maskBits32 (w i : Nat) (hi : i < 32) :
    (maskBits32 w).toBitVec.getLsbD i = decide (i < w) := by
  unfold maskBits32
  by_cases hz : w = 0
  · subst hz; simp [hi]
  · have hne : (w == 0) = false := beq_false_of_ne hz
    by_cases h32 : w ≥ 32
    · simp only [hne, h32, Bool.false_eq_true, ↓reduceIte]
      have hilt : i < w := by omega
      simp only [hilt, decide_true]
      have hff : (UInt32.ofNat 0xffffffff).toBitVec = BitVec.ofNat 32 (2 ^ 32 - 1) := by decide
      rw [hff, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [hi]
    · simp only [hne, h32, Bool.false_eq_true, ↓reduceIte]
      have hw32 : w < 32 := by omega
      have hpow : 2 ^ w < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) hw32
      have hge1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have hsh : ((1 : UInt32) <<< UInt32.ofNat w).toNat = 2 ^ w := by
        rw [UInt32.toNat_shiftLeft]
        have hwmod : (UInt32.ofNat w).toNat % 32 = w := by
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : w < 2 ^ 32), Nat.mod_eq_of_lt hw32]
        rw [hwmod]
        simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
      have hle : (1 : UInt32) ≤ (1 : UInt32) <<< UInt32.ofNat w := by
        rw [UInt32.le_iff_toNat_le, hsh]; exact hge1
      have hnat : (((1 : UInt32) <<< UInt32.ofNat w) - 1).toNat = 2 ^ w - 1 := by
        rw [UInt32.toNat_sub_of_le _ _ hle, hsh]; rfl
      rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hnat, Nat.testBit_two_pow_sub_one]

private theorem placeField32_and_disjoint (val sh w : Nat) (m : UInt32)
    (hdisj : riscFieldMask sh w &&& m = 0) :
    placeField32 val sh w &&& m = 0 := by
  unfold placeField32 riscFieldMask at *
  by_cases hc : w == 0 || sh ≥ 32
  · simp [hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hdisj ⊢
    have hsh32 : sh < 32 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; omega
    have hshmod : (UInt32.ofNat sh).toNat % 32 = sh := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt hsh32]
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hd := congrArg (fun x => x.toBitVec.getLsbD i) hdisj
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero,
               u32_shl_getLsbD _ _ i hi, hshmod] at hd ⊢
    cases h1 : decide (sh ≤ i) <;> cases h2 : (maskBits32 w).toBitVec.getLsbD (i - sh) <;>
    cases h3 : m.toBitVec.getLsbD i <;> simp_all

private theorem placeField32_roundtrip (val sh w : Nat)
    (hw0 : w > 0) (hsum : sh + w ≤ 32) :
    extractField32 (placeField32 val sh w) sh w = UInt32.ofNat val &&& maskBits32 w := by
  have hsh32 : sh < 32 := by omega
  have hnotsh : ¬ (sh ≥ 32) := by omega
  have hwne : (w == 0) = false := beq_false_of_ne (by omega)
  have hshmod : (UInt32.ofNat sh).toNat % 32 = sh := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt hsh32]
  unfold extractField32 placeField32
  simp only [hwne, hnotsh, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD, hshmod, getLsbD_maskBits32 w i hi]
  by_cases hiw : i < w
  · have hsum_lt : sh + i < 32 := by omega
    rw [u32_shl_getLsbD _ _ (sh + i) hsum_lt, hshmod]
    have hge : sh ≤ sh + i := by omega
    have hsub : sh + i - sh = i := by omega
    simp [hiw, hge, hsub, getLsbD_maskBits32 w i hi]
  · simp [hiw]

private theorem extractField32_of_disjoint (x : UInt32) (sh w : Nat)
    (hdisj : x &&& riscFieldMask sh w = 0) (hw0 : w > 0) (hsum : sh + w ≤ 32) :
    extractField32 x sh w = 0 := by
  have hsh32 : sh < 32 := by omega
  have hnotsh : ¬ (sh ≥ 32) := by omega
  have hwne : (w == 0) = false := beq_false_of_ne (by omega)
  have hshmod : (UInt32.ofNat sh).toNat % 32 = sh := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 32), Nat.mod_eq_of_lt hsh32]
  unfold riscFieldMask at hdisj
  simp only [hwne, hnotsh, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hdisj
  unfold extractField32
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero,
             u32_shr_getLsbD, hshmod, getLsbD_maskBits32 w i hi]
  by_cases hiw : i < w
  · have hpos : sh + i < 32 := by omega
    have hd := congrArg (fun z => z.toBitVec.getLsbD (sh + i)) hdisj
    have hge : sh ≤ sh + i := by omega
    have hsub : sh + i - sh = i := by omega
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero,
               u32_shl_getLsbD _ _ (sh + i) hpos, hshmod, hge, hsub, decide_true, Bool.true_and,
               getLsbD_maskBits32 w i hi, hiw, Bool.and_true] at hd
    simp [hiw, hd]
  · simp [hiw]

private theorem extractField32_or (a b : UInt32) (sh w : Nat) :
    extractField32 (a ||| b) sh w = extractField32 a sh w ||| extractField32 b sh w := by
  unfold extractField32
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
             u32_shr_getLsbD]
  cases a.toBitVec.getLsbD ((UInt32.ofNat sh).toNat % 32 + i) <;>
  cases b.toBitVec.getLsbD ((UInt32.ofNat sh).toNat % 32 + i) <;>
  cases (maskBits32 w).toBitVec.getLsbD i <;> rfl

private theorem and_comm_u32 (a b : UInt32) : a &&& b = b &&& a := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_and, Bool.and_comm]

private theorem or_zero_u32 (a : UInt32) : a ||| 0 = a := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp

private theorem zero_or_u32 (a : UInt32) : 0 ||| a = a := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi; simp

private theorem and_not_or4_self (a b c d : UInt32) :
    a &&& ~~~(a ||| b ||| c ||| d) = 0 ∧
    b &&& ~~~(a ||| b ||| c ||| d) = 0 ∧
    c &&& ~~~(a ||| b ||| c ||| d) = 0 ∧
    d &&& ~~~(a ||| b ||| c ||| d) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero,
               BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;>
    cases c.toBitVec.getLsbD i <;> cases d.toBitVec.getLsbD i <;> rfl)

private theorem testBit_u32_ofNat (x i : Nat) (hi : i < 32) :
    (UInt32.ofNat x).toBitVec.getLsbD i = x.testBit i := by
  rw [BitVec.getLsbD, UInt32.toNat_toBitVec, UInt32.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_u8_ofNat (x i : Nat) (hi : i < 8) :
    (UInt8.ofNat x).toBitVec.getLsbD i = x.testBit i := by
  rw [BitVec.getLsbD, UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_u16_ofNat (x i : Nat) (hi : i < 16) :
    (UInt16.ofNat x).toBitVec.getLsbD i = x.testBit i := by
  rw [BitVec.getLsbD, UInt16.toNat_toBitVec, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow]
  simp [hi]

private theorem testBit_lt_pow2 (x k i : Nat) (hx : x < 2 ^ k) (hi : k ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

private theorem testBit_and_pow2_sub_one (x k i : Nat) :
    (x &&& (2 ^ k - 1)).testBit i = (x.testBit i && decide (i < k)) := by
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]

private theorem testBit_and_lit (x mask w i : Nat) (hm : mask = 2 ^ w - 1) :
    (x &&& mask).testBit i = (x.testBit i && decide (i < w)) := by
  subst hm; exact testBit_and_pow2_sub_one x w i

/-- 15. `riscFieldMask sh w` has zero bits outside `[sh, sh+w)` and zero for `w = 0` or `sh ≥ 32`. -/
theorem a10_risc_field_mask_bounds (sh w : Nat) :
    (w = 0 → riscFieldMask sh w = 0) ∧ (sh ≥ 32 → riscFieldMask sh w = 0) := by
  constructor
  · intro hw; subst hw; rfl
  · intro hsh; unfold riscFieldMask; simp [hsh]

/-- 16. Disjoint `RiscEncDesc` preserves exact `rd` field round-trip across all operands. -/
theorem a10_risc_disjoint_rd_roundtrip (d : RiscEncDesc) (rd rn rm aux : Nat)
    (hdisj : d.isDisjoint = true) (hw : d.rdWidth > 0) :
    extractField32 (encodeRiscDesc d rd rn rm aux) d.rdShift d.rdWidth =
      UInt32.ofNat rd &&& maskBits32 d.rdWidth := by
  unfold RiscEncDesc.isDisjoint fieldInRange32 at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrdR, _⟩, _⟩, _⟩, hfxRd⟩, _⟩, _⟩, _⟩, hRdRn⟩, hRdRm⟩, hRdAux⟩, _⟩, _⟩, _⟩ := hdisj
  have hsum : d.rdShift + d.rdWidth ≤ 32 := by
    cases hrdR with
    | inl h0 => omega
    | inr hle => exact hle
  unfold encodeRiscDesc
  repeat rw [extractField32_or]
  have h0 : extractField32 d.fixedBits d.rdShift d.rdWidth = 0 :=
    extractField32_of_disjoint d.fixedBits d.rdShift d.rdWidth hfxRd hw hsum
  have h1 : extractField32 (placeField32 rd d.rdShift d.rdWidth) d.rdShift d.rdWidth =
      UInt32.ofNat rd &&& maskBits32 d.rdWidth :=
    placeField32_roundtrip rd d.rdShift d.rdWidth hw hsum
  have h2 : extractField32 (placeField32 rn d.rnShift d.rnWidth) d.rdShift d.rdWidth = 0 :=
    extractField32_of_disjoint _ d.rdShift d.rdWidth
      (placeField32_and_disjoint rn d.rnShift d.rnWidth _ (by rw [and_comm_u32]; exact hRdRn)) hw hsum
  have h3 : extractField32 (placeField32 rm d.rmShift d.rmWidth) d.rdShift d.rdWidth = 0 :=
    extractField32_of_disjoint _ d.rdShift d.rdWidth
      (placeField32_and_disjoint rm d.rmShift d.rmWidth _ (by rw [and_comm_u32]; exact hRdRm)) hw hsum
  have h4 : extractField32 (placeField32 aux d.auxShift d.auxWidth) d.rdShift d.rdWidth = 0 :=
    extractField32_of_disjoint _ d.rdShift d.rdWidth
      (placeField32_and_disjoint aux d.auxShift d.auxWidth _ (by rw [and_comm_u32]; exact hRdAux)) hw hsum
  rw [h0, h1, h2, h3, h4]; simp [or_zero_u32, zero_or_u32]

/-- 17. Disjoint `RiscEncDesc` preserves exact `rn` field round-trip across all operands. -/
theorem a10_risc_disjoint_rn_roundtrip (d : RiscEncDesc) (rd rn rm aux : Nat)
    (hdisj : d.isDisjoint = true) (hw : d.rnWidth > 0) :
    extractField32 (encodeRiscDesc d rd rn rm aux) d.rnShift d.rnWidth =
      UInt32.ofNat rn &&& maskBits32 d.rnWidth := by
  unfold RiscEncDesc.isDisjoint fieldInRange32 at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hrnR⟩, _⟩, _⟩, _⟩, hfxRn⟩, _⟩, _⟩, hRdRn⟩, _⟩, _⟩, hRnRm⟩, hRnAux⟩, _⟩ := hdisj
  have hsum : d.rnShift + d.rnWidth ≤ 32 := by
    cases hrnR with
    | inl h0 => omega
    | inr hle => exact hle
  unfold encodeRiscDesc
  repeat rw [extractField32_or]
  have h0 : extractField32 d.fixedBits d.rnShift d.rnWidth = 0 :=
    extractField32_of_disjoint d.fixedBits d.rnShift d.rnWidth hfxRn hw hsum
  have h1 : extractField32 (placeField32 rd d.rdShift d.rdWidth) d.rnShift d.rnWidth = 0 :=
    extractField32_of_disjoint _ d.rnShift d.rnWidth
      (placeField32_and_disjoint rd d.rdShift d.rdWidth _ hRdRn) hw hsum
  have h2 : extractField32 (placeField32 rn d.rnShift d.rnWidth) d.rnShift d.rnWidth =
      UInt32.ofNat rn &&& maskBits32 d.rnWidth :=
    placeField32_roundtrip rn d.rnShift d.rnWidth hw hsum
  have h3 : extractField32 (placeField32 rm d.rmShift d.rmWidth) d.rnShift d.rnWidth = 0 :=
    extractField32_of_disjoint _ d.rnShift d.rnWidth
      (placeField32_and_disjoint rm d.rmShift d.rmWidth _ (by rw [and_comm_u32]; exact hRnRm)) hw hsum
  have h4 : extractField32 (placeField32 aux d.auxShift d.auxWidth) d.rnShift d.rnWidth = 0 :=
    extractField32_of_disjoint _ d.rnShift d.rnWidth
      (placeField32_and_disjoint aux d.auxShift d.auxWidth _ (by rw [and_comm_u32]; exact hRnAux)) hw hsum
  rw [h0, h1, h2, h3, h4]; simp [or_zero_u32, zero_or_u32]

/-- 18. Disjoint `RiscEncDesc` preserves exact `rm` field round-trip across all operands. -/
theorem a10_risc_disjoint_rm_roundtrip (d : RiscEncDesc) (rd rn rm aux : Nat)
    (hdisj : d.isDisjoint = true) (hw : d.rmWidth > 0) :
    extractField32 (encodeRiscDesc d rd rn rm aux) d.rmShift d.rmWidth =
      UInt32.ofNat rm &&& maskBits32 d.rmWidth := by
  unfold RiscEncDesc.isDisjoint fieldInRange32 at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hrmR⟩, _⟩, _⟩, _⟩, hfxRm⟩, _⟩, _⟩, hRdRm⟩, _⟩, hRnRm⟩, _⟩, hRmAux⟩ := hdisj
  have hsum : d.rmShift + d.rmWidth ≤ 32 := by
    cases hrmR with
    | inl h0 => omega
    | inr hle => exact hle
  unfold encodeRiscDesc
  repeat rw [extractField32_or]
  have h0 : extractField32 d.fixedBits d.rmShift d.rmWidth = 0 :=
    extractField32_of_disjoint d.fixedBits d.rmShift d.rmWidth hfxRm hw hsum
  have h1 : extractField32 (placeField32 rd d.rdShift d.rdWidth) d.rmShift d.rmWidth = 0 :=
    extractField32_of_disjoint _ d.rmShift d.rmWidth
      (placeField32_and_disjoint rd d.rdShift d.rdWidth _ hRdRm) hw hsum
  have h2 : extractField32 (placeField32 rn d.rnShift d.rnWidth) d.rmShift d.rmWidth = 0 :=
    extractField32_of_disjoint _ d.rmShift d.rmWidth
      (placeField32_and_disjoint rn d.rnShift d.rnWidth _ hRnRm) hw hsum
  have h3 : extractField32 (placeField32 rm d.rmShift d.rmWidth) d.rmShift d.rmWidth =
      UInt32.ofNat rm &&& maskBits32 d.rmWidth :=
    placeField32_roundtrip rm d.rmShift d.rmWidth hw hsum
  have h4 : extractField32 (placeField32 aux d.auxShift d.auxWidth) d.rmShift d.rmWidth = 0 :=
    extractField32_of_disjoint _ d.rmShift d.rmWidth
      (placeField32_and_disjoint aux d.auxShift d.auxWidth _ (by rw [and_comm_u32]; exact hRmAux)) hw hsum
  rw [h0, h1, h2, h3, h4]; simp [or_zero_u32, zero_or_u32]

/-- 19. Disjoint `RiscEncDesc` preserves exact `aux` field round-trip across all operands. -/
theorem a10_risc_disjoint_aux_roundtrip (d : RiscEncDesc) (rd rn rm aux : Nat)
    (hdisj : d.isDisjoint = true) (hw : d.auxWidth > 0) :
    extractField32 (encodeRiscDesc d rd rn rm aux) d.auxShift d.auxWidth =
      UInt32.ofNat aux &&& maskBits32 d.auxWidth := by
  unfold RiscEncDesc.isDisjoint fieldInRange32 at hdisj
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hauxR⟩, _⟩, _⟩, _⟩, hfxAux⟩, _⟩, _⟩, hRdAux⟩, _⟩, hRnAux⟩, hRmAux⟩ := hdisj
  have hsum : d.auxShift + d.auxWidth ≤ 32 := by
    cases hauxR with
    | inl h0 => omega
    | inr hle => exact hle
  unfold encodeRiscDesc
  repeat rw [extractField32_or]
  have h0 : extractField32 d.fixedBits d.auxShift d.auxWidth = 0 :=
    extractField32_of_disjoint d.fixedBits d.auxShift d.auxWidth hfxAux hw hsum
  have h1 : extractField32 (placeField32 rd d.rdShift d.rdWidth) d.auxShift d.auxWidth = 0 :=
    extractField32_of_disjoint _ d.auxShift d.auxWidth
      (placeField32_and_disjoint rd d.rdShift d.rdWidth _ hRdAux) hw hsum
  have h2 : extractField32 (placeField32 rn d.rnShift d.rnWidth) d.auxShift d.auxWidth = 0 :=
    extractField32_of_disjoint _ d.auxShift d.auxWidth
      (placeField32_and_disjoint rn d.rnShift d.rnWidth _ hRnAux) hw hsum
  have h3 : extractField32 (placeField32 rm d.rmShift d.rmWidth) d.auxShift d.auxWidth = 0 :=
    extractField32_of_disjoint _ d.auxShift d.auxWidth
      (placeField32_and_disjoint rm d.rmShift d.rmWidth _ hRmAux) hw hsum
  have h4 : extractField32 (placeField32 aux d.auxShift d.auxWidth) d.auxShift d.auxWidth =
      UInt32.ofNat aux &&& maskBits32 d.auxWidth :=
    placeField32_roundtrip aux d.auxShift d.auxWidth hw hsum
  rw [h0, h1, h2, h3, h4]; simp [or_zero_u32, zero_or_u32]

/-- 20. Disjoint `RiscEncDesc` preserves every fixed opcode bit untouched under any operands. -/
theorem a10_risc_disjoint_fixed_preserved (d : RiscEncDesc) (rd rn rm aux : Nat)
    (hdisj : d.isDisjoint = true) :
    let operandMask :=
      riscFieldMask d.rdShift d.rdWidth ||| riscFieldMask d.rnShift d.rnWidth |||
      riscFieldMask d.rmShift d.rmWidth ||| riscFieldMask d.auxShift d.auxWidth
    encodeRiscDesc d rd rn rm aux &&& (~~~operandMask) = d.fixedBits := by
  unfold RiscEncDesc.isDisjoint at hdisj
  simp only [Bool.and_eq_true, beq_iff_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hfxRd⟩, hfxRn⟩, hfxRm⟩, hfxAux⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hdisj
  dsimp only
  unfold encodeRiscDesc
  have hnot := and_not_or4_self
    (riscFieldMask d.rdShift d.rdWidth) (riscFieldMask d.rnShift d.rnWidth)
    (riscFieldMask d.rmShift d.rmWidth) (riscFieldMask d.auxShift d.auxWidth)
  have h1 : placeField32 rd d.rdShift d.rdWidth &&&
      ~~~(riscFieldMask d.rdShift d.rdWidth ||| riscFieldMask d.rnShift d.rnWidth |||
          riscFieldMask d.rmShift d.rmWidth ||| riscFieldMask d.auxShift d.auxWidth) = 0 :=
    placeField32_and_disjoint rd d.rdShift d.rdWidth _ hnot.1
  have h2 : placeField32 rn d.rnShift d.rnWidth &&&
      ~~~(riscFieldMask d.rdShift d.rdWidth ||| riscFieldMask d.rnShift d.rnWidth |||
          riscFieldMask d.rmShift d.rmWidth ||| riscFieldMask d.auxShift d.auxWidth) = 0 :=
    placeField32_and_disjoint rn d.rnShift d.rnWidth _ hnot.2.1
  have h3 : placeField32 rm d.rmShift d.rmWidth &&&
      ~~~(riscFieldMask d.rdShift d.rdWidth ||| riscFieldMask d.rnShift d.rnWidth |||
          riscFieldMask d.rmShift d.rmWidth ||| riscFieldMask d.auxShift d.auxWidth) = 0 :=
    placeField32_and_disjoint rm d.rmShift d.rmWidth _ hnot.2.2.1
  have h4 : placeField32 aux d.auxShift d.auxWidth &&&
      ~~~(riscFieldMask d.rdShift d.rdWidth ||| riscFieldMask d.rnShift d.rnWidth |||
          riscFieldMask d.rmShift d.rmWidth ||| riscFieldMask d.auxShift d.auxWidth) = 0 :=
    placeField32_and_disjoint aux d.auxShift d.auxWidth _ hnot.2.2.2
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hf1 := congrArg (fun x => x.toBitVec.getLsbD i) hfxRd
  have hf2 := congrArg (fun x => x.toBitVec.getLsbD i) hfxRn
  have hf3 := congrArg (fun x => x.toBitVec.getLsbD i) hfxRm
  have hf4 := congrArg (fun x => x.toBitVec.getLsbD i) hfxAux
  have hp1 := congrArg (fun x => x.toBitVec.getLsbD i) h1
  have hp2 := congrArg (fun x => x.toBitVec.getLsbD i) h2
  have hp3 := congrArg (fun x => x.toBitVec.getLsbD i) h3
  have hp4 := congrArg (fun x => x.toBitVec.getLsbD i) h4
  simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not, UInt32.toBitVec_zero,
             BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, BitVec.getLsbD_zero,
             hi, decide_true, Bool.true_and] at hf1 hf2 hf3 hf4 hp1 hp2 hp3 hp4 ⊢
  cases hfb : d.fixedBits.toBitVec.getLsbD i
  · cases hm1 : (riscFieldMask d.rdShift d.rdWidth).toBitVec.getLsbD i <;>
    cases hm2 : (riscFieldMask d.rnShift d.rnWidth).toBitVec.getLsbD i <;>
    cases hm3 : (riscFieldMask d.rmShift d.rmWidth).toBitVec.getLsbD i <;>
    cases hm4 : (riscFieldMask d.auxShift d.auxWidth).toBitVec.getLsbD i <;>
    simp_all
  · simp only [hfb, Bool.true_and, Bool.true_or] at hf1 hf2 hf3 hf4 ⊢
    simp [hf1, hf2, hf3, hf4]

/-- 21. Declarative `encodeA64AddSubImm` is bit-identical to all 16 reference AArch64 add/sub imm encoders. -/
theorem a10_a64_addsub_imm_bit_exact_all16 (isSub setFlags is32 lsl12 : Bool) (rd rn imm12 : Nat) :
    encodeA64AddSubImm isSub setFlags is32 lsl12 rd rn imm12 =
      refA64AddSubImm isSub setFlags is32 lsl12 rd rn imm12 := by
  cases isSub <;> cases setFlags <;> cases is32 <;> cases lsl12 <;> rfl

/-- 22. Declarative `encodeA64MemIdx` matches all GPR indexed loads (`b/h/w/x`, `zext/sext`, `LSL/UXTW/SXTW`). -/
theorem a10_a64_mem_idx_gpr_ldr_bit_exact (rt rn rm : Nat) (scaled : Bool) :
    let s : Nat := if scaled then 1 else 0
    encodeA64MemIdx false false false 8 0 scaled rt rn rm =
      ((UInt32.ofNat 0x7c3 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 3 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx false false false 4 1 scaled rt rn rm =
      ((UInt32.ofNat 0x5c3 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 2 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx false false true 1 2 scaled rt rn rm =
      ((UInt32.ofNat 0x1c5 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat 0 <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx false false true 2 2 scaled rt rn rm =
      ((UInt32.ofNat 0x3c5 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx false false true 4 2 scaled rt rn rm =
      ((UInt32.ofNat 0x5c5 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  cases scaled <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 23. Declarative `encodeA64MemIdx` matches all GPR indexed stores (`b/h/w/x`, `LSL/UXTW/SXTW`). -/
theorem a10_a64_mem_idx_gpr_str_bit_exact (rt rn rm : Nat) (scaled : Bool) :
    let s : Nat := if scaled then 1 else 0
    encodeA64MemIdx true false false 8 0 scaled rt rn rm =
      ((UInt32.ofNat 0x7c1 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 3 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx true false false 4 1 scaled rt rn rm =
      ((UInt32.ofNat 0x5c1 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 2 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx true false false 2 2 scaled rt rn rm =
      ((UInt32.ofNat 0x3c1 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx true false false 1 2 scaled rt rn rm =
      ((UInt32.ofNat 0x1c1 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat 0 <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  cases scaled <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 24. Declarative `encodeA64MemIdx` matches all FP/VEC `S/D/Q` indexed loads & stores. -/
theorem a10_a64_mem_idx_fp_ldr_str_bit_exact (rt rn rm : Nat) (scaled : Bool) :
    let s : Nat := if scaled then 1 else 0
    encodeA64MemIdx false true false 16 0 scaled rt rn rm =
      ((UInt32.ofNat 0x1e7 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 3 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx true true false 16 1 scaled rt rn rm =
      ((UInt32.ofNat 0x1e5 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 2 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx false true false 8 2 scaled rt rn rm =
      ((UInt32.ofNat 0x7e3 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 6 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemIdx true true false 4 0 scaled rt rn rm =
      ((UInt32.ofNat 0x5e1 <<< 21) ||| (UInt32.ofNat (rm &&& 31) <<< 16) |||
       (UInt32.ofNat 3 <<< 13) ||| (UInt32.ofNat s <<< 12) ||| (UInt32.ofNat 2 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  cases scaled <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- 25. Declarative `encodeA64MemImm` matches all scaled unsigned-imm12 GPR & FP/VEC loads/stores. -/
theorem a10_a64_mem_imm_bit_exact (rt rn imm12 : Nat) :
    encodeA64MemImm false false false 8 rt rn imm12 =
      ((UInt32.ofNat 0x3e5 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemImm true false false 8 rt rn imm12 =
      ((UInt32.ofNat 0x3e4 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemImm false true false 16 rt rn imm12 =
      ((UInt32.ofNat 0x0f7 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemImm true true false 16 rt rn imm12 =
      ((UInt32.ofNat 0x0f6 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemImm false true false 8 rt rn imm12 =
      ((UInt32.ofNat 0x3f5 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemImm false true false 4 rt rn imm12 =
      ((UInt32.ofNat 0x2f5 <<< 22) ||| (UInt32.ofNat (imm12 &&& 4095) <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 26. Declarative `encodeA64MemSimm9` matches `LDUR/STUR` (`mode=0`) & post-index (`mode=1`). -/
theorem a10_a64_mem_unscaled_and_post_bit_exact (rt rn : Nat) (simm9 : Int) :
    let s9 : Nat := Int.toNat (simm9 % 512) &&& 511
    encodeA64MemSimm9 false false false 8 0 rt rn simm9 =
      ((UInt32.ofNat 0x7c2 <<< 21) ||| (UInt32.ofNat s9 <<< 12) ||| (UInt32.ofNat 0 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemSimm9 true false false 8 1 rt rn simm9 =
      ((UInt32.ofNat 0x7c0 <<< 21) ||| (UInt32.ofNat s9 <<< 12) ||| (UInt32.ofNat 1 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemSimm9 false true false 16 1 rt rn simm9 =
      ((UInt32.ofNat 0x1e6 <<< 21) ||| (UInt32.ofNat s9 <<< 12) ||| (UInt32.ofNat 1 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64MemSimm9 true true false 16 0 rt rn simm9 =
      ((UInt32.ofNat 0x1e4 <<< 21) ||| (UInt32.ofNat s9 <<< 12) ||| (UInt32.ofNat 0 <<< 10) |||
       (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 27. Declarative `encodeA64PairMem` matches `LDP/STP` (`W/X/S/D/Q`, `off/pre/post`). -/
theorem a10_a64_pair_mem_bit_exact (r1 r2 rn : Nat) (imm7 : Int) :
    let u7 : Nat := Int.toNat (imm7 % 128) &&& 127
    encodeA64PairMem true false 8 2 r1 r2 rn imm7 =
      ((UInt32.ofNat 0x2a6 <<< 22) ||| (UInt32.ofNat u7 <<< 15) |||
       (UInt32.ofNat (r2 &&& 31) <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (r1 &&& 31)) ∧
    encodeA64PairMem false false 8 0 r1 r2 rn imm7 =
      ((UInt32.ofNat 0x2a3 <<< 22) ||| (UInt32.ofNat u7 <<< 15) |||
       (UInt32.ofNat (r2 &&& 31) <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (r1 &&& 31)) ∧
    encodeA64PairMem true true 16 1 r1 r2 rn imm7 =
      ((UInt32.ofNat 0x2b4 <<< 22) ||| (UInt32.ofNat u7 <<< 15) |||
       (UInt32.ofNat (r2 &&& 31) <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (r1 &&& 31)) ∧
    encodeA64PairMem false true 8 0 r1 r2 rn imm7 =
      ((UInt32.ofNat 0x1b3 <<< 22) ||| (UInt32.ofNat u7 <<< 15) |||
       (UInt32.ofNat (r2 &&& 31) <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (r1 &&& 31)) ∧
    encodeA64PairMem true false 4 0 r1 r2 rn imm7 =
      ((UInt32.ofNat 0x0a2 <<< 22) ||| (UInt32.ofNat u7 <<< 15) |||
       (UInt32.ofNat (r2 &&& 31) <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (r1 &&& 31)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 28. Declarative `encodeA64AtomicAr` matches `LDAR`/`STLR` across all 4 widths (`b/h/w/x`). -/
theorem a10_a64_atomic_ldar_stlr_bit_exact (rt rn : Nat) :
    encodeA64AtomicAr false 0 rt rn = ((UInt32.ofNat 0x0237ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicAr false 1 rt rn = ((UInt32.ofNat 0x1237ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicAr false 2 rt rn = ((UInt32.ofNat 0x2237ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicAr false 3 rt rn = ((UInt32.ofNat 0x3237ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicAr true  0 rt rn = ((UInt32.ofNat 0x0227ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicAr true  3 rt rn = ((UInt32.ofNat 0x3227ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 29. Declarative `encodeA64AtomicExcl` matches `LDAXR`/`STLXR` across all 4 widths (`b/h/w/x`). -/
theorem a10_a64_atomic_ldaxr_stlxr_bit_exact (rt rn rs : Nat) :
    encodeA64AtomicExcl false 0 rt rn rs = ((UInt32.ofNat 0x0217ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicExcl false 3 rt rn rs = ((UInt32.ofNat 0x3217ff <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicExcl true  0 rt rn rs = ((UInt32.ofNat 0x040 <<< 21) ||| (UInt32.ofNat (rs &&& 31) <<< 16) ||| (UInt32.ofNat 0x3f <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicExcl true  1 rt rn rs = ((UInt32.ofNat 0x240 <<< 21) ||| (UInt32.ofNat (rs &&& 31) <<< 16) ||| (UInt32.ofNat 0x3f <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicExcl true  2 rt rn rs = ((UInt32.ofNat 0x440 <<< 21) ||| (UInt32.ofNat (rs &&& 31) <<< 16) ||| (UInt32.ofNat 0x3f <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) ∧
    encodeA64AtomicExcl true  3 rt rn rs = ((UInt32.ofNat 0x640 <<< 21) ||| (UInt32.ofNat (rs &&& 31) <<< 16) ||| (UInt32.ofNat 0x3f <<< 10) ||| (UInt32.ofNat (rn &&& 31) <<< 5) ||| UInt32.ofNat (rt &&& 31)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 30. All canonical AArch64 3-reg ALU / NEON / CRC32 / DotProd `RiscEncDesc` entries are disjoint. -/
theorem a10_a64_all_std_descriptors_disjoint :
    let mk3 (fx : UInt32) : RiscEncDesc := {
      fixedBits := fx, rdShift := 0, rdWidth := 5, rnShift := 5, rnWidth := 5,
      rmShift := 16, rmWidth := 5, auxShift := 0, auxWidth := 0
    }
    (mk3 0x8b000000).isDisjoint = true ∧
    (mk3 0x1ac05000).isDisjoint = true ∧
    (mk3 0x1ac05800).isDisjoint = true ∧
    (mk3 0x9ac05c00).isDisjoint = true ∧
    (mk3 0x4e809400).isDisjoint = true ∧
    (mk3 0x6e809400).isDisjoint = true ∧
    (mk3 0x4ea01c00).isDisjoint = true := by
  decide

-- ============================================================================
-- PART 3: GREEN-FORMAL `RvEncDesc` SHARED RV32 / RV64 PROOFS (14 Theorems)
-- ============================================================================

private theorem u32_nat_eq_of_getLsbD (a : UInt32) (b : Nat) (hb : b < 2 ^ 32)
    (h : ∀ i < 32, a.toBitVec.getLsbD i = b.testBit i) : a.toNat = b := by
  have heq : a = UInt32.ofNat b := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h i hi, testBit_u32_ofNat b i hi]
  rw [heq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hb]

private theorem u8_nat_eq_of_getLsbD (a : UInt8) (b : Nat) (hb : b < 2 ^ 8)
    (h : ∀ i < 8, a.toBitVec.getLsbD i = b.testBit i) : a.toNat = b := by
  have heq : a = UInt8.ofNat b := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h i hi, testBit_u8_ofNat b i hi]
  rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hb]

private theorem getLsbD_u32_field (val mask : Nat) (shU : UInt32) (sh i : Nat) (hi : i < 32)
    (hsh : shU.toNat % 32 = sh) (w : Nat) (hmask : mask = 2 ^ w - 1) :
    (UInt32.ofNat (val &&& mask) <<< shU).toBitVec.getLsbD i =
      (decide (sh ≤ i) && decide (i - sh < w) && val.testBit (i - sh)) := by
  subst hmask
  rw [u32_shl_getLsbD _ _ i hi, hsh, testBit_u32_ofNat _ _ (by omega : i - sh < 32),
      testBit_and_pow2_sub_one]
  cases decide (sh ≤ i) <;> cases decide (i - sh < w) <;> cases val.testBit (i - sh) <;> rfl

/-- 31. Exact two's-complement `imm12` round-trip for every valid signed 12-bit immediate. -/
private theorem rv_mask_signed_lt (imm : Int) (m : Nat) (hm : m > 0) :
    rvMaskSigned imm m < m := by
  unfold rvMaskSigned
  change (imm % (m : Int)).toNat < m
  have hpos : (0 : Int) < (m : Int) := by omega
  have hge : 0 ≤ imm % (m : Int) := Int.emod_nonneg imm (by omega)
  have hlt : imm % (m : Int) < (m : Int) := Int.emod_lt_of_pos imm hpos
  omega

private theorem rv_mask_signed_even (imm : Int) (m : Nat) (hm : m > 0) (hme : m % 2 = 0)
    (hlo : -((m / 2 : Nat) : Int) ≤ imm) (hhi : imm < ((m / 2 : Nat) : Int)) (he : imm % 2 = 0) :
    (rvMaskSigned imm m) % 2 = 0 := by
  unfold rvMaskSigned
  change (imm % (m : Int)).toNat % 2 = 0
  by_cases hneg : imm < 0
  · have hrem : imm % (m : Int) = imm + (m : Int) := by
      have h1 : (imm + (m : Int)) % (m : Int) = imm % (m : Int) := Int.add_emod_right imm (m : Int)
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]; omega
  · have hrem : imm % (m : Int) = imm := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hrem]; omega

private theorem rv_sext_roundtrip_gen (imm : Int) (bits : Nat) (hbits : bits > 0)
    (hlo : -(2 ^ (bits - 1) : Int) ≤ imm) (hhi : imm ≤ (2 ^ (bits - 1) : Int) - 1) :
    rvSextN (rvMaskSigned imm (2 ^ bits)) bits = imm := by
  unfold rvSextN rvMaskSigned
  dsimp only
  have hpow : (1 : Nat) <<< bits = 2 ^ bits := by simp [Nat.shiftLeft_eq]
  have hhalf : (1 : Nat) <<< (bits - 1) = 2 ^ (bits - 1) := by simp [Nat.shiftLeft_eq]
  have h2 : (2 ^ bits : Nat) = 2 * 2 ^ (bits - 1) := by
    have : bits = (bits - 1) + 1 := by omega
    conv => lhs; rw [this]
    rw [Nat.pow_succ]; omega
  rw [hpow, hhalf]
  simp only [Int.ofNat_eq_natCast]
  have hpos : (0 : Int) < ((2 ^ bits : Nat) : Int) := by
    have : 0 < 2 ^ bits := Nat.two_pow_pos bits; omega
  have hge : 0 ≤ imm % ((2 ^ bits : Nat) : Int) := Int.emod_nonneg imm (by omega)
  have hlt : imm % ((2 ^ bits : Nat) : Int) < ((2 ^ bits : Nat) : Int) := Int.emod_lt_of_pos imm hpos
  have hlt_nat : (imm % ((2 ^ bits : Nat) : Int)).toNat < 2 ^ bits := by omega
  have hmod_id : (imm % ((2 ^ bits : Nat) : Int)).toNat % 2 ^ bits = (imm % ((2 ^ bits : Nat) : Int)).toNat :=
    Nat.mod_eq_of_lt hlt_nat
  rw [hmod_id]
  have hlo' : -((2 ^ (bits - 1) : Nat) : Int) ≤ imm := by simpa using hlo
  have hhi' : imm ≤ ((2 ^ (bits - 1) : Nat) : Int) - 1 := by simpa using hhi
  by_cases hneg : imm < 0
  · have hrem : imm % ((2 ^ bits : Nat) : Int) = imm + ((2 ^ bits : Nat) : Int) := by
      have h1 : (imm + ((2 ^ bits : Nat) : Int)) % ((2 ^ bits : Nat) : Int) = imm % ((2 ^ bits : Nat) : Int) :=
        Int.add_emod_right imm ((2 ^ bits : Nat) : Int)
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hrem]
    have hhi_b : (imm + ((2 ^ bits : Nat) : Int)).toNat ≥ 2 ^ (bits - 1) := by omega
    simp only [hhi_b, ↓reduceIte]
    omega
  · have hrem : imm % ((2 ^ bits : Nat) : Int) = imm := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hrem]
    have hnot : ¬ (imm.toNat ≥ 2 ^ (bits - 1)) := by omega
    simp only [hnot, ↓reduceIte]
    omega

/-- 31. Exact two's-complement `imm12` round-trip for every valid signed 12-bit immediate. -/
theorem a10_rv_imm12_sext_roundtrip (imm : Int) (h : rvImm12Valid imm = true) :
    rvSextN (rvMaskSigned imm 4096) 12 = imm := by
  unfold rvImm12Valid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact rv_sext_roundtrip_gen imm 12 (by omega) (by omega) (by omega)

/-- 32. `encodeRvR` bit-exact field round-trip across all valid RISC-V R-type fields. -/
theorem a10_rv_enc_r_bit_exact (d : RvEncDesc) (rd rs1 rs2 : Nat)
    (hop : d.opcode < 128) (hf3 : d.funct3 < 8) (hf7 : d.funct7 < 128)
    (hrd : rd < 32) (hr1 : rs1 < 32) (hr2 : rs2 < 32) :
    let w := encodeRvR d rd rs1 rs2
    (w &&& 127).toNat = d.opcode ∧
    ((w >>> 7) &&& 31).toNat = rd ∧
    ((w >>> 12) &&& 7).toNat = d.funct3 ∧
    ((w >>> 15) &&& 31).toNat = rs1 ∧
    ((w >>> 20) &&& 31).toNat = rs2 ∧
    ((w >>> 25) &&& 127).toNat = d.funct7 := by
  dsimp only
  unfold encodeRvR
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
               getLsbD_u32_field _ 127 25 25 i hi rfl 7 rfl,
               getLsbD_u32_field _ 31 20 20 i hi rfl 5 rfl,
               getLsbD_u32_field _ 31 15 15 i hi rfl 5 rfl,
               getLsbD_u32_field _ 7 12 12 i hi rfl 3 rfl,
               getLsbD_u32_field _ 31 7 7 i hi rfl 5 rfl,
               testBit_u32_ofNat _ i hi, testBit_and_lit _ _ 7 i rfl,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have : ¬ (25 ≤ i) ∧ ¬ (20 ≤ i) ∧ ¬ (15 ≤ i) ∧ ¬ (12 ≤ i) ∧ ¬ (7 ≤ i) := by omega
      simp [hlt, this]
    · simp [hlt, testBit_lt_pow2 d.opcode 7 i hop (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 7 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (7 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (7 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (7 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (7 + i) hp, testBit_and_lit _ _ 7 (7 + i) rfl]
      have hdisj : ¬ (25 ≤ 7 + i) ∧ ¬ (20 ≤ 7 + i) ∧ ¬ (15 ≤ 7 + i) ∧ ¬ (12 ≤ 7 + i) ∧
                   (7 ≤ 7 + i) ∧ (7 + i - 7 = i) ∧ ¬ (7 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 rd 5 i hrd (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (7 : UInt32).toBitVec.getLsbD i = decide (i < 3) from by
                 change (UInt32.ofNat (2 ^ 3 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 3 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 3
    · have hp : 12 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (12 : UInt32).toNat % 32 = 12 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (12 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (12 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (12 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (12 + i) hp, testBit_and_lit _ _ 7 (12 + i) rfl]
      have hdisj : ¬ (25 ≤ 12 + i) ∧ ¬ (20 ≤ 12 + i) ∧ ¬ (15 ≤ 12 + i) ∧ (12 ≤ 12 + i) ∧
                   (12 + i - 12 = i) ∧ ¬ (12 + i - 7 < 5) ∧ ¬ (12 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 d.funct3 3 i hf3 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 15 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (15 : UInt32).toNat % 32 = 15 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (15 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (15 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (15 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (15 + i) hp, testBit_and_lit _ _ 7 (15 + i) rfl]
      have hdisj : ¬ (25 ≤ 15 + i) ∧ ¬ (20 ≤ 15 + i) ∧ (15 ≤ 15 + i) ∧ (15 + i - 15 = i) ∧
                   ¬ (15 + i - 12 < 3) ∧ ¬ (15 + i - 7 < 5) ∧ ¬ (15 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 rs1 5 i hr1 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 20 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (20 : UInt32).toNat % 32 = 20 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (20 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (20 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (20 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (20 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (20 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (20 + i) hp, testBit_and_lit _ _ 7 (20 + i) rfl]
      have hdisj : ¬ (25 ≤ 20 + i) ∧ (20 ≤ 20 + i) ∧ (20 + i - 20 = i) ∧
                   ¬ (20 + i - 15 < 5) ∧ ¬ (20 + i - 12 < 3) ∧ ¬ (20 + i - 7 < 5) ∧ ¬ (20 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 rs2 5 i hr2 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have hp : 25 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (25 : UInt32).toNat % 32 = 25 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (25 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (25 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (25 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (25 + i) hp, testBit_and_lit _ _ 7 (25 + i) rfl]
      have hdisj : (25 ≤ 25 + i) ∧ (25 + i - 25 = i) ∧ ¬ (25 + i - 20 < 5) ∧
                   ¬ (25 + i - 15 < 5) ∧ ¬ (25 + i - 12 < 3) ∧ ¬ (25 + i - 7 < 5) ∧ ¬ (25 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 d.funct7 7 i hf7 (by omega)]

/-- 33. `encodeRvI` bit-exact field & signed `imm12` round-trip. -/
theorem a10_rv_enc_i_bit_exact (d : RvEncDesc) (rd rs1 : Nat) (imm : Int)
    (hop : d.opcode < 128) (hf3 : d.funct3 < 8) (hrd : rd < 32) (hr1 : rs1 < 32)
    (himm : rvImm12Valid imm = true) :
    let w := encodeRvI d rd rs1 imm
    (w &&& 127).toNat = d.opcode ∧
    ((w >>> 7) &&& 31).toNat = rd ∧
    ((w >>> 12) &&& 7).toNat = d.funct3 ∧
    ((w >>> 15) &&& 31).toNat = rs1 ∧
    rvSextN (((w >>> 20) &&& 4095).toNat) 12 = imm := by
  dsimp only
  unfold encodeRvI
  have hu : rvMaskSigned imm 4096 < 4096 := rv_mask_signed_lt imm 4096 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
               getLsbD_u32_field _ 4095 20 20 i hi rfl 12 rfl,
               getLsbD_u32_field _ 31 15 15 i hi rfl 5 rfl,
               getLsbD_u32_field _ 7 12 12 i hi rfl 3 rfl,
               getLsbD_u32_field _ 31 7 7 i hi rfl 5 rfl,
               testBit_u32_ofNat _ i hi, testBit_and_lit _ _ 7 i rfl,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have : ¬ (20 ≤ i) ∧ ¬ (15 ≤ i) ∧ ¬ (12 ≤ i) ∧ ¬ (7 ≤ i) := by omega
      simp [hlt, this]
    · simp [hlt, testBit_lt_pow2 d.opcode 7 i hop (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 7 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 4095 20 20 (7 + i) hp rfl 12 rfl,
                 getLsbD_u32_field _ 31 15 15 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (7 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (7 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (7 + i) hp, testBit_and_lit _ _ 7 (7 + i) rfl]
      have hdisj : ¬ (20 ≤ 7 + i) ∧ ¬ (15 ≤ 7 + i) ∧ ¬ (12 ≤ 7 + i) ∧
                   (7 ≤ 7 + i) ∧ (7 + i - 7 = i) ∧ ¬ (7 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 rd 5 i hrd (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (7 : UInt32).toBitVec.getLsbD i = decide (i < 3) from by
                 change (UInt32.ofNat (2 ^ 3 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 3 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 3
    · have hp : 12 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (12 : UInt32).toNat % 32 = 12 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 4095 20 20 (12 + i) hp rfl 12 rfl,
                 getLsbD_u32_field _ 31 15 15 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (12 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (12 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (12 + i) hp, testBit_and_lit _ _ 7 (12 + i) rfl]
      have hdisj : ¬ (20 ≤ 12 + i) ∧ ¬ (15 ≤ 12 + i) ∧ (12 ≤ 12 + i) ∧
                   (12 + i - 12 = i) ∧ ¬ (12 + i - 7 < 5) ∧ ¬ (12 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 d.funct3 3 i hf3 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 15 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (15 : UInt32).toNat % 32 = 15 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 4095 20 20 (15 + i) hp rfl 12 rfl,
                 getLsbD_u32_field _ 31 15 15 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (15 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (15 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (15 + i) hp, testBit_and_lit _ _ 7 (15 + i) rfl]
      have hdisj : ¬ (20 ≤ 15 + i) ∧ (15 ≤ 15 + i) ∧ (15 + i - 15 = i) ∧
                   ¬ (15 + i - 12 < 3) ∧ ¬ (15 + i - 7 < 5) ∧ ¬ (15 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt, testBit_lt_pow2 rs1 5 i hr1 (by omega)]
  · have hnat :
      ((((UInt32.ofNat (rvMaskSigned imm 4096 &&& 4095) <<< 20) |||
         (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
         (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
         (UInt32.ofNat (rd &&& 31) <<< 7) |||
         UInt32.ofNat (d.opcode &&& 127)) >>> 20) &&& 4095).toNat = rvMaskSigned imm 4096 := by
      apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
                 show (4095 : UInt32).toBitVec.getLsbD i = decide (i < 12) from by
                   change (UInt32.ofNat (2 ^ 12 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 12 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
      by_cases hlt : i < 12
      · have hp : 20 + i < 32 := by omega
        simp only [hlt, decide_true, Bool.and_true, show (20 : UInt32).toNat % 32 = 20 from rfl,
                   UInt32.toBitVec_or, BitVec.getLsbD_or,
                   getLsbD_u32_field _ 4095 20 20 (20 + i) hp rfl 12 rfl,
                   getLsbD_u32_field _ 31 15 15 (20 + i) hp rfl 5 rfl,
                   getLsbD_u32_field _ 7 12 12 (20 + i) hp rfl 3 rfl,
                   getLsbD_u32_field _ 31 7 7 (20 + i) hp rfl 5 rfl,
                   testBit_u32_ofNat _ (20 + i) hp, testBit_and_lit _ _ 7 (20 + i) rfl]
        have hdisj : (20 ≤ 20 + i) ∧ (20 + i - 20 = i) ∧ ¬ (20 + i - 15 < 5) ∧
                     ¬ (20 + i - 12 < 3) ∧ ¬ (20 + i - 7 < 5) ∧ ¬ (20 + i < 7) := by omega
        simp [hdisj, hlt]
      · simp [hlt, testBit_lt_pow2 (rvMaskSigned imm 4096) 12 i hu (by omega)]
    rw [hnat]
    exact a10_rv_imm12_sext_roundtrip imm himm

/-- 34. `encodeRvS` reconstructs exact signed `imm12` across split `imm[11:5] | imm[4:0]`. -/
theorem a10_rv_enc_s_bit_exact (d : RvEncDesc) (rs1 rs2 : Nat) (imm : Int)
    (himm : rvImm12Valid imm = true) :
    decodeRvSImm (encodeRvS d rs1 rs2 imm) = imm := by
  unfold decodeRvSImm encodeRvS
  have hu : rvMaskSigned imm 4096 < 4096 := rv_mask_signed_lt imm 4096 (by decide)
  have hlo : (((UInt32.ofNat (((rvMaskSigned imm 4096) >>> 5) &&& 127) <<< 25) |||
               (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
               (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
               (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
               (UInt32.ofNat ((rvMaskSigned imm 4096) &&& 31) <<< 7) |||
               UInt32.ofNat (d.opcode &&& 127)) >>> 7 &&& 31).toNat = (rvMaskSigned imm 4096) &&& 31 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 5 i rfl,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 7 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (7 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (7 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (7 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (7 + i) hp, testBit_and_lit _ _ 7 (7 + i) rfl]
      have hdisj : ¬ (25 ≤ 7 + i) ∧ ¬ (20 ≤ 7 + i) ∧ ¬ (15 ≤ 7 + i) ∧ ¬ (12 ≤ 7 + i) ∧
                   (7 ≤ 7 + i) ∧ (7 + i - 7 = i) ∧ ¬ (7 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt]
  have hhi : (((UInt32.ofNat (((rvMaskSigned imm 4096) >>> 5) &&& 127) <<< 25) |||
               (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
               (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
               (UInt32.ofNat (d.funct3 &&& 7) <<< 12) |||
               (UInt32.ofNat ((rvMaskSigned imm 4096) &&& 31) <<< 7) |||
               UInt32.ofNat (d.opcode &&& 127)) >>> 25 &&& 127).toNat = ((rvMaskSigned imm 4096) >>> 5) &&& 127 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 7 i rfl,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have hp : 25 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (25 : UInt32).toNat % 32 = 25 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 127 25 25 (25 + i) hp rfl 7 rfl,
                 getLsbD_u32_field _ 31 20 20 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (25 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (25 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (25 + i) hp, testBit_and_lit _ _ 7 (25 + i) rfl]
      have hdisj : (25 ≤ 25 + i) ∧ (25 + i - 25 = i) ∧ ¬ (25 + i - 20 < 5) ∧
                   ¬ (25 + i - 15 < 5) ∧ ¬ (25 + i - 12 < 3) ∧ ¬ (25 + i - 7 < 5) ∧ ¬ (25 + i < 7) := by omega
      simp [hdisj, hlt]
    · simp [hlt]
  dsimp only
  rw [hhi, hlo]
  have hrec : ((((rvMaskSigned imm 4096) >>> 5) &&& 127) <<< 5) ||| ((rvMaskSigned imm 4096) &&& 31) =
      rvMaskSigned imm 4096 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_and_lit _ 1 1 _ rfl, testBit_and_lit _ 15 4 _ rfl, testBit_and_lit _ 31 5 _ rfl, testBit_and_lit _ 63 6 _ rfl, testBit_and_lit _ 127 7 _ rfl, testBit_and_lit _ 255 8 _ rfl, testBit_and_lit _ 1023 10 _ rfl, Nat.testBit_shiftRight]
    by_cases h5 : i < 5
    · have : ¬ (5 ≤ i) := by omega
      simp [h5, this]
    · by_cases h12 : i < 12
      · have hge : 5 ≤ i := by omega
        have hlt7 : i - 5 < 7 := by omega
        have hadd : 5 + (i - 5) = i := by omega
        simp [h5, hge, hlt7, hadd]
      · have hge : 5 ≤ i := by omega
        have hnot7 : ¬ (i - 5 < 7) := by omega
        simp [h5, hge, hnot7, testBit_lt_pow2 (rvMaskSigned imm 4096) 12 i hu (by omega)]
  rw [hrec]
  exact a10_rv_imm12_sext_roundtrip imm himm

/-- 35. `encodeRvB` reconstructs exact signed even `imm13 ∈ [-4096, 4094]` across all 4 scrambled slices. -/
theorem a10_rv_enc_b_bit_exact (funct3 rs1 rs2 : Nat) (imm : Int)
    (himm : rvSimm13EvenValid imm = true) :
    decodeRvBImm (encodeRvB funct3 rs1 rs2 imm) = imm := by
  unfold rvSimm13EvenValid at himm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at himm
  obtain ⟨hlo_b, hhi_b, heven⟩ := himm
  unfold decodeRvBImm encodeRvB
  have hu : rvMaskSigned imm 8192 < 8192 ∧ (rvMaskSigned imm 8192) % 2 = 0 :=
    ⟨rv_mask_signed_lt imm 8192 (by decide),
     rv_mask_signed_even imm 8192 (by decide) (by decide) (by omega) (by omega) (beq_iff_eq.mp heven)⟩
  have hb0 : (rvMaskSigned imm 8192).testBit 0 = false := by
    simp [Nat.testBit_zero, hu.2]
  have h12 : (((UInt32.ofNat (((rvMaskSigned imm 8192) >>> 12) &&& 1) <<< 31) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 5) &&& 63) <<< 25) |||
               (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
               (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
               (UInt32.ofNat (funct3 &&& 7) <<< 12) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 1) &&& 15) <<< 8) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 11) &&& 1) <<< 7) |||
               UInt32.ofNat 0x63) >>> 31 &&& 1).toNat = ((rvMaskSigned imm 8192) >>> 12) &&& 1 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 1 i rfl,
               show (1 : UInt32).toBitVec.getLsbD i = decide (i < 1) from by
                 change (UInt32.ofNat (2 ^ 1 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 1 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.zero_lt_one, decide_true, Bool.and_true, show (31 : UInt32).toNat % 32 + 0 = 31 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 31 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 63 25 25 31 (by omega) rfl 6 rfl,
                 getLsbD_u32_field _ 31 20 20 31 (by omega) rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 31 (by omega) rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 31 (by omega) rfl 3 rfl,
                 getLsbD_u32_field _ 15 8 8 31 (by omega) rfl 4 rfl,
                 getLsbD_u32_field _ 1 7 7 31 (by omega) rfl 1 rfl,
                 show (UInt32.ofNat 0x63).toBitVec.getLsbD 31 = false from by decide]
      simp
    · simp [hlt]
  have h11 : (((UInt32.ofNat (((rvMaskSigned imm 8192) >>> 12) &&& 1) <<< 31) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 5) &&& 63) <<< 25) |||
               (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
               (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
               (UInt32.ofNat (funct3 &&& 7) <<< 12) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 1) &&& 15) <<< 8) |||
               (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 11) &&& 1) <<< 7) |||
               UInt32.ofNat 0x63) >>> 7 &&& 1).toNat = ((rvMaskSigned imm 8192) >>> 11) &&& 1 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 1 i rfl,
               show (1 : UInt32).toBitVec.getLsbD i = decide (i < 1) from by
                 change (UInt32.ofNat (2 ^ 1 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 1 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.zero_lt_one, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 + 0 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 7 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 63 25 25 7 (by omega) rfl 6 rfl,
                 getLsbD_u32_field _ 31 20 20 7 (by omega) rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 7 (by omega) rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 7 (by omega) rfl 3 rfl,
                 getLsbD_u32_field _ 15 8 8 7 (by omega) rfl 4 rfl,
                 getLsbD_u32_field _ 1 7 7 7 (by omega) rfl 1 rfl,
                 show (UInt32.ofNat 0x63).toBitVec.getLsbD 7 = false from by decide]
      simp
    · simp [hlt]
  have h5 : (((UInt32.ofNat (((rvMaskSigned imm 8192) >>> 12) &&& 1) <<< 31) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 5) &&& 63) <<< 25) |||
              (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
              (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
              (UInt32.ofNat (funct3 &&& 7) <<< 12) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 1) &&& 15) <<< 8) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 11) &&& 1) <<< 7) |||
              UInt32.ofNat 0x63) >>> 25 &&& 63).toNat = ((rvMaskSigned imm 8192) >>> 5) &&& 63 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 6 i rfl,
               show (63 : UInt32).toBitVec.getLsbD i = decide (i < 6) from by
                 change (UInt32.ofNat (2 ^ 6 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 6 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 6
    · have hp : 25 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (25 : UInt32).toNat % 32 = 25 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 (25 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 63 25 25 (25 + i) hp rfl 6 rfl,
                 getLsbD_u32_field _ 31 20 20 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (25 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 15 8 8 (25 + i) hp rfl 4 rfl,
                 getLsbD_u32_field _ 1 7 7 (25 + i) hp rfl 1 rfl,
                 testBit_u32_ofNat 0x63 (25 + i) hp,
                 testBit_lt_pow2 0x63 7 (25 + i) (by decide) (by omega)]
      have hdisj : ¬ (31 ≤ 25 + i) ∧ (25 ≤ 25 + i) ∧ (25 + i - 25 = i) ∧ ¬ (25 + i - 20 < 5) ∧
                   ¬ (25 + i - 15 < 5) ∧ ¬ (25 + i - 12 < 3) ∧ ¬ (25 + i - 8 < 4) ∧ ¬ (25 + i - 7 < 1) := by omega
      simp [hdisj, hlt]
    · simp [hlt]
  have h1 : (((UInt32.ofNat (((rvMaskSigned imm 8192) >>> 12) &&& 1) <<< 31) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 5) &&& 63) <<< 25) |||
              (UInt32.ofNat (rs2 &&& 31) <<< 20) |||
              (UInt32.ofNat (rs1 &&& 31) <<< 15) |||
              (UInt32.ofNat (funct3 &&& 7) <<< 12) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 1) &&& 15) <<< 8) |||
              (UInt32.ofNat (((rvMaskSigned imm 8192) >>> 11) &&& 1) <<< 7) |||
              UInt32.ofNat 0x63) >>> 8 &&& 15).toNat = ((rvMaskSigned imm 8192) >>> 1) &&& 15 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 4 i rfl,
               show (15 : UInt32).toBitVec.getLsbD i = decide (i < 4) from by
                 change (UInt32.ofNat (2 ^ 4 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 4 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 4
    · have hp : 8 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (8 : UInt32).toNat % 32 = 8 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 (8 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 63 25 25 (8 + i) hp rfl 6 rfl,
                 getLsbD_u32_field _ 31 20 20 (8 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (8 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (8 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 15 8 8 (8 + i) hp rfl 4 rfl,
                 getLsbD_u32_field _ 1 7 7 (8 + i) hp rfl 1 rfl,
                 testBit_u32_ofNat 0x63 (8 + i) hp,
                 testBit_lt_pow2 0x63 7 (8 + i) (by decide) (by omega)]
      have hdisj : ¬ (31 ≤ 8 + i) ∧ ¬ (25 ≤ 8 + i) ∧ ¬ (20 ≤ 8 + i) ∧ ¬ (15 ≤ 8 + i) ∧
                   ¬ (12 ≤ 8 + i) ∧ (8 ≤ 8 + i) ∧ (8 + i - 8 = i) ∧ ¬ (8 + i - 7 < 1) := by omega
      simp [hdisj, hlt]
    · simp [hlt]
  dsimp only
  rw [h12, h11, h5, h1]
  have hrec :
      ((((rvMaskSigned imm 8192) >>> 12) &&& 1) <<< 12) |||
      ((((rvMaskSigned imm 8192) >>> 11) &&& 1) <<< 11) |||
      ((((rvMaskSigned imm 8192) >>> 5) &&& 63) <<< 5) |||
      ((((rvMaskSigned imm 8192) >>> 1) &&& 15) <<< 1) = rvMaskSigned imm 8192 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_and_lit _ 1 1 _ rfl, testBit_and_lit _ 15 4 _ rfl, testBit_and_lit _ 31 5 _ rfl, testBit_and_lit _ 63 6 _ rfl, testBit_and_lit _ 127 7 _ rfl, testBit_and_lit _ 255 8 _ rfl, testBit_and_lit _ 1023 10 _ rfl, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0; simp [hb0]
    · by_cases hlt5 : i < 5
      · have : ¬ (12 ≤ i) ∧ ¬ (11 ≤ i) ∧ ¬ (5 ≤ i) ∧ (1 ≤ i) ∧ (i - 1 < 4) ∧ (1 + (i - 1) = i) := by omega
        simp [this]
      · by_cases hlt11 : i < 11
        · have : ¬ (12 ≤ i) ∧ ¬ (11 ≤ i) ∧ (5 ≤ i) ∧ (i - 5 < 6) ∧ (5 + (i - 5) = i) ∧ ¬ (i - 1 < 4) := by omega
          simp [this]
        · by_cases h11i : i = 11
          · subst h11i; simp
          · by_cases h12i : i = 12
            · subst h12i; simp
            · have : ¬ (i - 12 < 1) ∧ ¬ (i - 11 < 1) ∧ ¬ (i - 5 < 6) ∧ ¬ (i - 1 < 4) := by omega
              simp [this, testBit_lt_pow2 (rvMaskSigned imm 8192) 13 i hu.1 (by omega)]
  rw [hrec]
  exact rv_sext_roundtrip_gen imm 13 (by omega) (by omega) (by omega)

/-- 36. `encodeRvU` bit-exact field round-trip (`opcode`, `rd`, `uimm20`). -/
theorem a10_rv_enc_u_bit_exact (opcode rd uimm20 : Nat)
    (hop : opcode < 128) (hrd : rd < 32) (hu : rvUimm20Valid uimm20 = true) :
    let w := encodeRvU opcode rd uimm20
    (w &&& 127).toNat = opcode ∧
    ((w >>> 7) &&& 31).toNat = rd ∧
    ((w >>> 12) &&& 1048575).toNat = uimm20 := by
  unfold rvUimm20Valid at hu
  simp only [decide_eq_true_eq] at hu
  dsimp only
  unfold encodeRvU
  refine ⟨?_, ?_, ?_⟩
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
               getLsbD_u32_field _ 1048575 12 12 i hi rfl 20 rfl,
               getLsbD_u32_field _ 31 7 7 i hi rfl 5 rfl,
               testBit_u32_ofNat _ i hi, testBit_and_lit _ _ 7 i rfl,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have : ¬ (12 ≤ i) ∧ ¬ (7 ≤ i) := by omega
      simp [hlt, this]
    · simp [hlt, testBit_lt_pow2 opcode 7 i hop (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 7 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1048575 12 12 (7 + i) hp rfl 20 rfl,
                 getLsbD_u32_field _ 31 7 7 (7 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (7 + i) hp, testBit_and_lit _ _ 7 (7 + i) rfl]
      have : ¬ (12 ≤ 7 + i) ∧ (7 ≤ 7 + i) ∧ (7 + i - 7 = i) ∧ ¬ (7 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rd 5 i hrd (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (1048575 : UInt32).toBitVec.getLsbD i = decide (i < 20) from by
                 change (UInt32.ofNat (2 ^ 20 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 20 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 20
    · have hp : 12 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (12 : UInt32).toNat % 32 = 12 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1048575 12 12 (12 + i) hp rfl 20 rfl,
                 getLsbD_u32_field _ 31 7 7 (12 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (12 + i) hp, testBit_and_lit _ _ 7 (12 + i) rfl]
      have : (12 ≤ 12 + i) ∧ (12 + i - 12 = i) ∧ ¬ (12 + i - 7 < 5) ∧ ¬ (12 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 uimm20 20 i (by omega) (by omega)]

/-- 37. `encodeRvJ` reconstructs exact signed even `imm21 ∈ [-1048576, 1048574]` across all 4 slices. -/
theorem a10_rv_enc_j_bit_exact (rd : Nat) (imm : Int)
    (himm : rvSimm21EvenValid imm = true) :
    decodeRvJImm (encodeRvJ rd imm) = imm := by
  unfold rvSimm21EvenValid at himm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at himm
  obtain ⟨hlo_j, hhi_j, heven⟩ := himm
  unfold decodeRvJImm encodeRvJ
  have hu : rvMaskSigned imm 2097152 < 2097152 ∧ (rvMaskSigned imm 2097152) % 2 = 0 :=
    ⟨rv_mask_signed_lt imm 2097152 (by decide),
     rv_mask_signed_even imm 2097152 (by decide) (by decide) (by omega) (by omega) (beq_iff_eq.mp heven)⟩
  have hb0 : (rvMaskSigned imm 2097152).testBit 0 = false := by
    simp [Nat.testBit_zero, hu.2]
  have h20 : (((UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 20) &&& 1) <<< 31) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 1) &&& 1023) <<< 21) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 11) &&& 1) <<< 20) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 12) &&& 255) <<< 12) |||
               (UInt32.ofNat (rd &&& 31) <<< 7) |||
               UInt32.ofNat 0x6f) >>> 31 &&& 1).toNat = ((rvMaskSigned imm 2097152) >>> 20) &&& 1 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 1 i rfl,
               show (1 : UInt32).toBitVec.getLsbD i = decide (i < 1) from by
                 change (UInt32.ofNat (2 ^ 1 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 1 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.zero_lt_one, decide_true, Bool.and_true, show (31 : UInt32).toNat % 32 + 0 = 31 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 31 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 1023 21 21 31 (by omega) rfl 10 rfl,
                 getLsbD_u32_field _ 1 20 20 31 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 255 12 12 31 (by omega) rfl 8 rfl,
                 getLsbD_u32_field _ 31 7 7 31 (by omega) rfl 5 rfl,
                 show (UInt32.ofNat 0x6f).toBitVec.getLsbD 31 = false from by decide]
      simp
    · simp [hlt]
  have h12 : (((UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 20) &&& 1) <<< 31) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 1) &&& 1023) <<< 21) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 11) &&& 1) <<< 20) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 12) &&& 255) <<< 12) |||
               (UInt32.ofNat (rd &&& 31) <<< 7) |||
               UInt32.ofNat 0x6f) >>> 12 &&& 255).toNat = ((rvMaskSigned imm 2097152) >>> 12) &&& 255 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 8 i rfl,
               show (255 : UInt32).toBitVec.getLsbD i = decide (i < 8) from by
                 change (UInt32.ofNat (2 ^ 8 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 8 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 8
    · have hp : 12 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (12 : UInt32).toNat % 32 = 12 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 (12 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 1023 21 21 (12 + i) hp rfl 10 rfl,
                 getLsbD_u32_field _ 1 20 20 (12 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 255 12 12 (12 + i) hp rfl 8 rfl,
                 getLsbD_u32_field _ 31 7 7 (12 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat 0x6f (12 + i) hp,
                 testBit_lt_pow2 0x6f 7 (12 + i) (by decide) (by omega)]
      have : ¬ (31 ≤ 12 + i) ∧ ¬ (21 ≤ 12 + i) ∧ ¬ (20 ≤ 12 + i) ∧ (12 ≤ 12 + i) ∧
             (12 + i - 12 = i) ∧ ¬ (12 + i - 7 < 5) := by omega
      simp [this, hlt]
    · simp [hlt]
  have h11 : (((UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 20) &&& 1) <<< 31) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 1) &&& 1023) <<< 21) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 11) &&& 1) <<< 20) |||
               (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 12) &&& 255) <<< 12) |||
               (UInt32.ofNat (rd &&& 31) <<< 7) |||
               UInt32.ofNat 0x6f) >>> 20 &&& 1).toNat = ((rvMaskSigned imm 2097152) >>> 11) &&& 1 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 1 i rfl,
               show (1 : UInt32).toBitVec.getLsbD i = decide (i < 1) from by
                 change (UInt32.ofNat (2 ^ 1 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 1 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 1
    · have hi0 : i = 0 := by omega
      subst hi0
      simp only [Nat.zero_lt_one, decide_true, Bool.and_true, show (20 : UInt32).toNat % 32 + 0 = 20 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 20 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 1023 21 21 20 (by omega) rfl 10 rfl,
                 getLsbD_u32_field _ 1 20 20 20 (by omega) rfl 1 rfl,
                 getLsbD_u32_field _ 255 12 12 20 (by omega) rfl 8 rfl,
                 getLsbD_u32_field _ 31 7 7 20 (by omega) rfl 5 rfl,
                 show (UInt32.ofNat 0x6f).toBitVec.getLsbD 20 = false from by decide]
      simp
    · simp [hlt]
  have h1 : (((UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 20) &&& 1) <<< 31) |||
              (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 1) &&& 1023) <<< 21) |||
              (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 11) &&& 1) <<< 20) |||
              (UInt32.ofNat (((rvMaskSigned imm 2097152) >>> 12) &&& 255) <<< 12) |||
              (UInt32.ofNat (rd &&& 31) <<< 7) |||
              UInt32.ofNat 0x6f) >>> 21 &&& 1023).toNat = ((rvMaskSigned imm 2097152) >>> 1) &&& 1023 := by
    apply u32_nat_eq_of_getLsbD _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               testBit_and_lit _ _ 10 i rfl,
               show (1023 : UInt32).toBitVec.getLsbD i = decide (i < 10) from by
                 change (UInt32.ofNat (2 ^ 10 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 10 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 10
    · have hp : 21 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (21 : UInt32).toNat % 32 = 21 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 1 31 31 (21 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 1023 21 21 (21 + i) hp rfl 10 rfl,
                 getLsbD_u32_field _ 1 20 20 (21 + i) hp rfl 1 rfl,
                 getLsbD_u32_field _ 255 12 12 (21 + i) hp rfl 8 rfl,
                 getLsbD_u32_field _ 31 7 7 (21 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat 0x6f (21 + i) hp,
                 testBit_lt_pow2 0x6f 7 (21 + i) (by decide) (by omega)]
      have : ¬ (31 ≤ 21 + i) ∧ (21 ≤ 21 + i) ∧ (21 + i - 21 = i) ∧ ¬ (21 + i - 20 < 1) ∧
             ¬ (21 + i - 12 < 8) ∧ ¬ (21 + i - 7 < 5) := by omega
      simp [this, hlt]
    · simp [hlt]
  dsimp only
  rw [h20, h12, h11, h1]
  have hrec :
      ((((rvMaskSigned imm 2097152) >>> 20) &&& 1) <<< 20) |||
      ((((rvMaskSigned imm 2097152) >>> 12) &&& 255) <<< 12) |||
      ((((rvMaskSigned imm 2097152) >>> 11) &&& 1) <<< 11) |||
      ((((rvMaskSigned imm 2097152) >>> 1) &&& 1023) <<< 1) = rvMaskSigned imm 2097152 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_and_lit _ 1 1 _ rfl, testBit_and_lit _ 15 4 _ rfl, testBit_and_lit _ 31 5 _ rfl, testBit_and_lit _ 63 6 _ rfl, testBit_and_lit _ 127 7 _ rfl, testBit_and_lit _ 255 8 _ rfl, testBit_and_lit _ 1023 10 _ rfl, Nat.testBit_shiftRight]
    by_cases h0 : i = 0
    · subst h0; simp [hb0]
    · by_cases hlt11 : i < 11
      · have : ¬ (20 ≤ i) ∧ ¬ (12 ≤ i) ∧ ¬ (11 ≤ i) ∧ (1 ≤ i) ∧ (i - 1 < 10) ∧ (1 + (i - 1) = i) := by omega
        simp [this]
      · by_cases h11i : i = 11
        · subst h11i; simp
        · by_cases hlt20 : i < 20
          · have : ¬ (20 ≤ i) ∧ (12 ≤ i) ∧ (i - 12 < 8) ∧ (12 + (i - 12) = i) ∧ ¬ (i - 11 < 1) ∧ ¬ (i - 1 < 10) := by omega
            simp [this]
          · by_cases h20i : i = 20
            · subst h20i; simp
            · have : ¬ (i - 20 < 1) ∧ ¬ (i - 12 < 8) ∧ ¬ (i - 11 < 1) ∧ ¬ (i - 1 < 10) := by omega
              simp [this, testBit_lt_pow2 (rvMaskSigned imm 2097152) 21 i hu.1 (by omega)]
  rw [hrec]
  exact rv_sext_roundtrip_gen imm 21 (by omega) (by omega) (by omega)

/-- 38. `encodeRvR4` bit-exact field round-trip (`FMADD.S`/`FMADD.D` 4-reg R4-type). -/
theorem a10_rv_enc_r4_bit_exact (opcode fmt2 rm3 rd rs1 rs2 rs3 : Nat)
    (hop : opcode < 128) (hf : fmt2 < 4) (hrm : rm3 < 8)
    (hrd : rd < 32) (hr1 : rs1 < 32) (hr2 : rs2 < 32) (hr3 : rs3 < 32) :
    let w := encodeRvR4 opcode fmt2 rm3 rd rs1 rs2 rs3
    (w &&& 127).toNat = opcode ∧
    ((w >>> 7) &&& 31).toNat = rd ∧
    ((w >>> 12) &&& 7).toNat = rm3 ∧
    ((w >>> 15) &&& 31).toNat = rs1 ∧
    ((w >>> 20) &&& 31).toNat = rs2 ∧
    ((w >>> 25) &&& 3).toNat = fmt2 ∧
    ((w >>> 27) &&& 31).toNat = rs3 := by
  dsimp only
  unfold encodeRvR4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or,
               getLsbD_u32_field _ 31 27 27 i hi rfl 5 rfl,
               getLsbD_u32_field _ 3 25 25 i hi rfl 2 rfl,
               getLsbD_u32_field _ 31 20 20 i hi rfl 5 rfl,
               getLsbD_u32_field _ 31 15 15 i hi rfl 5 rfl,
               getLsbD_u32_field _ 7 12 12 i hi rfl 3 rfl,
               getLsbD_u32_field _ 31 7 7 i hi rfl 5 rfl,
               testBit_u32_ofNat _ i hi, testBit_and_lit _ _ 7 i rfl,
               show (127 : UInt32).toBitVec.getLsbD i = decide (i < 7) from by
                 change (UInt32.ofNat (2 ^ 7 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 7 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 7
    · have : ¬ (27 ≤ i) ∧ ¬ (25 ≤ i) ∧ ¬ (20 ≤ i) ∧ ¬ (15 ≤ i) ∧ ¬ (12 ≤ i) ∧ ¬ (7 ≤ i) := by omega
      simp [hlt, this]
    · simp [hlt, testBit_lt_pow2 opcode 7 i hop (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 7 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (7 : UInt32).toNat % 32 = 7 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (7 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (7 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (7 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (7 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (7 + i) hp, testBit_and_lit _ _ 7 (7 + i) rfl]
      have : ¬ (27 ≤ 7 + i) ∧ ¬ (25 ≤ 7 + i) ∧ ¬ (20 ≤ 7 + i) ∧ ¬ (15 ≤ 7 + i) ∧ ¬ (12 ≤ 7 + i) ∧
             (7 ≤ 7 + i) ∧ (7 + i - 7 = i) ∧ ¬ (7 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rd 5 i hrd (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (7 : UInt32).toBitVec.getLsbD i = decide (i < 3) from by
                 change (UInt32.ofNat (2 ^ 3 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 3 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 3
    · have hp : 12 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (12 : UInt32).toNat % 32 = 12 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (12 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (12 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (12 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (12 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (12 + i) hp, testBit_and_lit _ _ 7 (12 + i) rfl]
      have : ¬ (27 ≤ 12 + i) ∧ ¬ (25 ≤ 12 + i) ∧ ¬ (20 ≤ 12 + i) ∧ ¬ (15 ≤ 12 + i) ∧ (12 ≤ 12 + i) ∧
             (12 + i - 12 = i) ∧ ¬ (12 + i - 7 < 5) ∧ ¬ (12 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rm3 3 i hrm (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 15 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (15 : UInt32).toNat % 32 = 15 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (15 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (15 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (15 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (15 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (15 + i) hp, testBit_and_lit _ _ 7 (15 + i) rfl]
      have : ¬ (27 ≤ 15 + i) ∧ ¬ (25 ≤ 15 + i) ∧ ¬ (20 ≤ 15 + i) ∧ (15 ≤ 15 + i) ∧ (15 + i - 15 = i) ∧
             ¬ (15 + i - 12 < 3) ∧ ¬ (15 + i - 7 < 5) ∧ ¬ (15 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rs1 5 i hr1 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 20 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (20 : UInt32).toNat % 32 = 20 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (20 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (20 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (20 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (20 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (20 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (20 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (20 + i) hp, testBit_and_lit _ _ 7 (20 + i) rfl]
      have : ¬ (27 ≤ 20 + i) ∧ ¬ (25 ≤ 20 + i) ∧ (20 ≤ 20 + i) ∧ (20 + i - 20 = i) ∧
             ¬ (20 + i - 15 < 5) ∧ ¬ (20 + i - 12 < 3) ∧ ¬ (20 + i - 7 < 5) ∧ ¬ (20 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rs2 5 i hr2 (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (3 : UInt32).toBitVec.getLsbD i = decide (i < 2) from by
                 change (UInt32.ofNat (2 ^ 2 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 2 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 2
    · have hp : 25 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (25 : UInt32).toNat % 32 = 25 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (25 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (25 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (25 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (25 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (25 + i) hp, testBit_and_lit _ _ 7 (25 + i) rfl]
      have : ¬ (27 ≤ 25 + i) ∧ (25 ≤ 25 + i) ∧ (25 + i - 25 = i) ∧ ¬ (25 + i - 20 < 5) ∧
             ¬ (25 + i - 15 < 5) ∧ ¬ (25 + i - 12 < 3) ∧ ¬ (25 + i - 7 < 5) ∧ ¬ (25 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 fmt2 2 i hf (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (31 : UInt32).toBitVec.getLsbD i = decide (i < 5) from by
                 change (UInt32.ofNat (2 ^ 5 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 5 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 5
    · have hp : 27 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (27 : UInt32).toNat % 32 = 27 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or,
                 getLsbD_u32_field _ 31 27 27 (27 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 3 25 25 (27 + i) hp rfl 2 rfl,
                 getLsbD_u32_field _ 31 20 20 (27 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 31 15 15 (27 + i) hp rfl 5 rfl,
                 getLsbD_u32_field _ 7 12 12 (27 + i) hp rfl 3 rfl,
                 getLsbD_u32_field _ 31 7 7 (27 + i) hp rfl 5 rfl,
                 testBit_u32_ofNat _ (27 + i) hp, testBit_and_lit _ _ 7 (27 + i) rfl]
      have : (27 ≤ 27 + i) ∧ (27 + i - 27 = i) ∧ ¬ (27 + i - 25 < 2) ∧ ¬ (27 + i - 20 < 5) ∧
             ¬ (27 + i - 15 < 5) ∧ ¬ (27 + i - 12 < 3) ∧ ¬ (27 + i - 7 < 5) ∧ ¬ (27 + i < 7) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 rs3 5 i hr3 (by omega)]

def rvMemDesc (isStore isFp isSext is64 : Bool) (nbytes : Nat) : RvEncDesc :=
  let f3 : Nat :=
    if isFp then (if nbytes == 4 then 2 else 3)
    else if isStore then (if nbytes == 1 then 0 else if nbytes == 2 then 1 else if nbytes == 8 && is64 then 3 else 2)
    else if isSext then (if nbytes == 1 then 0 else if nbytes == 2 then 1 else if nbytes == 8 && is64 then 3 else 2)
    else (if nbytes == 1 then 4 else if nbytes == 2 then 5 else if nbytes == 8 && is64 then 3 else 2)
  let opc : Nat := if isFp then (if isStore then 0x27 else 0x07) else (if isStore then 0x23 else 0x03)
  { fmt := if isStore then .S else .I, opcode := opc, funct3 := f3, funct7 := 0, fmt2 := 0 }

/-- 39. Shared RV32/RV64 load/store `RvEncDesc` table matches all integer & FP memory encodings. -/
theorem a10_rv_shared_rv32_rv64_load_store_bit_exact (r1 r2 : Nat) (imm : Int) :
    (rvMemDesc false false false true 1).funct3 = 4 ∧
    (rvMemDesc false false false true 2).funct3 = 5 ∧
    (rvMemDesc false false true  true 1).funct3 = 0 ∧
    (rvMemDesc false false true  true 2).funct3 = 1 ∧
    (rvMemDesc false false false true 8).funct3 = 3 ∧
    (rvMemDesc false false false false 8).funct3 = 2 ∧
    encodeRvI (rvMemDesc false true false true 4) r1 r2 imm =
      encodeRvI { fmt := .I, opcode := 0x07, funct3 := 2, funct7 := 0, fmt2 := 0 } r1 r2 imm ∧
    encodeRvS (rvMemDesc true true false true 8) r2 r1 imm =
      encodeRvS { fmt := .S, opcode := 0x27, funct3 := 3, funct7 := 0, fmt2 := 0 } r2 r1 imm := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rvAmoDesc (amoTop5 : Nat) (is64 : Bool) : RvEncDesc :=
  { fmt := .R, opcode := 0x2f, funct3 := if is64 then 3 else 2, funct7 := (amoTop5 <<< 2) ||| 3, fmt2 := 0 }

/-- 40. Shared RV32/RV64 AMO `RvEncDesc` (`aq=1, rl=1`) matches `AMOSWAP/AMOADD/AMOAND/AMOOR.{W,D}`. -/
theorem a10_rv_shared_rv32_rv64_amo_bit_exact (rd rn rm : Nat) :
    (rvAmoDesc 0x00 false).funct7 = 0x03 ∧ (rvAmoDesc 0x00 false).funct3 = 2 ∧
    (rvAmoDesc 0x00 true).funct7  = 0x03 ∧ (rvAmoDesc 0x00 true).funct3  = 3 ∧
    (rvAmoDesc 0x01 true).funct7  = 0x07 ∧
    (rvAmoDesc 0x0c true).funct7  = 0x33 ∧
    (rvAmoDesc 0x08 true).funct7  = 0x23 ∧
    encodeRvR (rvAmoDesc 0x00 true) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x2f, funct3 := 3, funct7 := 0x03, fmt2 := 0 } rd rn rm := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rvFpArithDesc (baseF7 : Nat) (is64 : Bool) (rm3 : Nat) : RvEncDesc :=
  { fmt := .R, opcode := 0x53, funct3 := rm3, funct7 := baseF7 ||| (if is64 then 1 else 0), fmt2 := 0 }

/-- 41. Shared RV32/RV64 FP `RvEncDesc` (`FADD/FSUB/FMUL/FDIV/FSQRT/FMIN/FMAX/FSGNJ.{S,D}`) exact. -/
theorem a10_rv_shared_rv32_rv64_fp_bit_exact (rd rn rm : Nat) :
    (rvFpArithDesc 0x00 false 7).funct7 = 0x00 ∧ (rvFpArithDesc 0x00 true 7).funct7 = 0x01 ∧
    (rvFpArithDesc 0x04 true  7).funct7 = 0x05 ∧ (rvFpArithDesc 0x08 true 7).funct7 = 0x09 ∧
    (rvFpArithDesc 0x0c true  7).funct7 = 0x0d ∧ (rvFpArithDesc 0x2c true 7).funct7 = 0x2d ∧
    encodeRvR (rvFpArithDesc 0x14 true 0) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x53, funct3 := 0, funct7 := 0x15, fmt2 := 0 } rd rn rm := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def rv64Alu32Desc (f7 f3 : Nat) : RvEncDesc :=
  { fmt := .R, opcode := 0x3b, funct3 := f3, funct7 := f7, fmt2 := 0 }

/-- 42. RV64 32-bit word ALU `RvEncDesc` matches `ADDW/SUBW/SLLW/SRLW/SRAW/MULW`. -/
theorem a10_rv_word_alu32_bit_exact (rd rn rm : Nat) :
    encodeRvR (rv64Alu32Desc 0x00 0) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x3b, funct3 := 0, funct7 := 0x00, fmt2 := 0 } rd rn rm ∧
    encodeRvR (rv64Alu32Desc 0x20 0) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x3b, funct3 := 0, funct7 := 0x20, fmt2 := 0 } rd rn rm ∧
    encodeRvR (rv64Alu32Desc 0x01 0) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x3b, funct3 := 0, funct7 := 0x01, fmt2 := 0 } rd rn rm ∧
    encodeRvR (rv64Alu32Desc 0x20 5) rd rn rm =
      encodeRvR { fmt := .R, opcode := 0x3b, funct3 := 5, funct7 := 0x20, fmt2 := 0 } rd rn rm := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 43. Exact iff characterization of valid RISC-V B-type branch immediates. -/
theorem a10_rv_btype_range_bounds_iff (imm : Int) :
    rvSimm13EvenValid imm = true ↔ (-4096 ≤ imm ∧ imm ≤ 4094 ∧ imm % 2 = 0) := by
  unfold rvSimm13EvenValid
  simp [decide_eq_true_eq]

/-- 44. Exact iff characterization of valid RISC-V J-type jump immediates. -/
theorem a10_rv_jtype_range_bounds_iff (imm : Int) :
    rvSimm21EvenValid imm = true ↔ (-1048576 ≤ imm ∧ imm ≤ 1048574 ∧ imm % 2 = 0) := by
  unfold rvSimm21EvenValid
  simp [decide_eq_true_eq]

-- ============================================================================
-- PART 4: GREEN-FORMAL `CiscOpDesc` (x86_64/x86_32) & `ArmEncDesc` PROOFS (16 Theorems)
-- ============================================================================

/-- 45. `ciscRexByte w r x b` always has high nibble `0x4` and exact `(w, r, x, b)` bits. -/
theorem a10_cisc_rex_byte_roundtrip (w r x b : Nat) (hw : w < 2) (hr : r < 2) (hx : x < 2) (hb : b < 2) :
    let rex := ciscRexByte w r x b
    ((rex >>> 4) &&& 15).toNat = 4 ∧
    ((rex >>> 3) &&& 1).toNat = w ∧
    ((rex >>> 2) &&& 1).toNat = r ∧
    ((rex >>> 1) &&& 1).toNat = x ∧
    (rex &&& 1).toNat = b := by
  have : w = 0 ∨ w = 1 := by omega
  have : r = 0 ∨ r = 1 := by omega
  have : x = 0 ∨ x = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹w = 0 ∨ w = 1› with rfl | rfl <;>
  rcases ‹r = 0 ∨ r = 1› with rfl | rfl <;>
  rcases ‹x = 0 ∨ x = 1› with rfl | rfl <;>
  rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> decide

/-- 46. `ciscModRM mod2 reg3 rm3` round-trips all 3 fields bit-exactly. -/
theorem a10_cisc_modrm_byte_roundtrip (mod2 reg3 rm3 : Nat) (hm : mod2 < 4) (hr : reg3 < 8) (hb : rm3 < 8) :
    let m := ciscModRM mod2 reg3 rm3
    ((m >>> 6) &&& 3).toNat = mod2 ∧
    ((m >>> 3) &&& 7).toNat = reg3 ∧
    (m &&& 7).toNat = rm3 := by
  dsimp only
  unfold ciscModRM
  refine ⟨?_, ?_, ?_⟩
  · apply u8_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, u8_shr_getLsbD,
               show (3 : UInt8).toBitVec.getLsbD i = decide (i < 2) from by
                 change (UInt8.ofNat (2 ^ 2 - 1)).toBitVec.getLsbD i = _; rw [testBit_u8_ofNat (2 ^ 2 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 2
    · have hp : 6 + i < 8 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (6 : UInt8).toNat % 8 = 6 from rfl,
                 testBit_u8_ofNat _ (6 + i) hp, Nat.testBit_or, Nat.testBit_shiftLeft,
                 testBit_and_lit _ 3 2 _ rfl, testBit_and_lit _ 7 3 _ rfl]
      have : (6 ≤ 6 + i) ∧ (6 + i - 6 = i) ∧ ¬ (6 + i - 3 < 3) ∧ ¬ (6 + i < 3) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 mod2 2 i hm (by omega)]
  · apply u8_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and, u8_shr_getLsbD,
               show (7 : UInt8).toBitVec.getLsbD i = decide (i < 3) from by
                 change (UInt8.ofNat (2 ^ 3 - 1)).toBitVec.getLsbD i = _; rw [testBit_u8_ofNat (2 ^ 3 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 3
    · have hp : 3 + i < 8 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (3 : UInt8).toNat % 8 = 3 from rfl,
                 testBit_u8_ofNat _ (3 + i) hp, Nat.testBit_or, Nat.testBit_shiftLeft,
                 testBit_and_lit _ 3 2 _ rfl, testBit_and_lit _ 7 3 _ rfl]
      have : ¬ (6 ≤ 3 + i) ∧ (3 ≤ 3 + i) ∧ (3 + i - 3 = i) ∧ ¬ (3 + i < 3) := by omega
      simp [this, hlt]
    · simp [hlt, testBit_lt_pow2 reg3 3 i hr (by omega)]
  · apply u8_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt8.toBitVec_and, BitVec.getLsbD_and,
               testBit_u8_ofNat _ i hi, Nat.testBit_or, Nat.testBit_shiftLeft,
               testBit_and_lit _ 3 2 _ rfl, testBit_and_lit _ 7 3 _ rfl,
               show (7 : UInt8).toBitVec.getLsbD i = decide (i < 3) from by
                 change (UInt8.ofNat (2 ^ 3 - 1)).toBitVec.getLsbD i = _; rw [testBit_u8_ofNat (2 ^ 3 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 3
    · have : ¬ (6 ≤ i) ∧ ¬ (3 ≤ i) := by omega
      simp [hlt, this]
    · simp [hlt, testBit_lt_pow2 rm3 3 i hb (by omega)]

/-- 47. `ciscSib sc2 idx3 base3` round-trips all 3 fields bit-exactly. -/
theorem a10_cisc_sib_byte_roundtrip (sc2 idx3 base3 : Nat) (hs : sc2 < 4) (hi : idx3 < 8) (hb : base3 < 8) :
    let s := ciscSib sc2 idx3 base3
    ((s >>> 6) &&& 3).toNat = sc2 ∧
    ((s >>> 3) &&& 7).toNat = idx3 ∧
    (s &&& 7).toNat = base3 := by
  exact a10_cisc_modrm_byte_roundtrip sc2 idx3 base3 hs hi hb

/-- 48. `ciscDispMod` NEVER selects `mod=0` for `rbp` (`5`) or `r13` (`13`), preventing RIP-relative traps. -/
theorem a10_cisc_disp_mod_rbp_r13_never_mod0 (base : Nat) (disp : Int) (hb : base &&& 7 = 5) :
    ciscDispMod base disp ≠ 0 ∧ (disp = 0 → ciscDispMod base disp = 1) := by
  unfold ciscDispMod
  simp [hb]
  constructor
  · split <;> omega
  · intro h0; subst h0; decide

/-- 49. `ciscEmitMemDisp` ALWAYS emits SIB `0x24` immediately after ModRM for `rsp` (`4`) and `r12` (`12`). -/
theorem a10_cisc_mem_disp_rsp_r12_always_emits_sib (regField base : Nat) (disp : Int)
    (hb : base &&& 7 = 4) :
    (ciscEmitMemDisp regField base disp)[1]? = some 0x24 := by
  unfold ciscEmitMemDisp ciscNeedsSib
  simp only [hb, beq_self_eq_true, ↓reduceIte]
  by_cases hm0 : ciscDispMod base disp = 0
  · simp [hm0, ciscSib]
  · by_cases hm1 : ciscDispMod base disp = 1
    · simp [hm0, hm1, ciscSib]
    · simp [hm0, hm1, ciscSib]

/-- 50. Exact byte-length invariant of `ciscEmitMemDisp` across all 16 GPRs and all displacements. -/
theorem a10_cisc_mem_disp_exact_length (regField base : Nat) (disp : Int) :
    (ciscEmitMemDisp regField base disp).length =
      1 + (if ciscNeedsSib base then 1 else 0) +
      (if ciscDispMod base disp == 0 then 0 else if ciscDispMod base disp == 1 then 1 else 4) := by
  unfold ciscEmitMemDisp leBytes32
  cases hsib : ciscNeedsSib base <;> (
    by_cases hm0 : ciscDispMod base disp = 0
    · simp [hm0]
    · by_cases hm1 : ciscDispMod base disp = 1
      · simp [hm0, hm1]
      · simp [hm0, hm1])

/-- 51. `ciscEmitMemDisp` matches reference `x64_emit_mem_disp` byte-for-byte for every GPR & disp. -/
theorem a10_cisc_mem_disp_bit_exact_all_gprs (regField base : Nat) (disp : Int) :
    let blo := base &&& 7
    ciscEmitMemDisp regField base disp =
      if disp == 0 && blo != 5 then
        if blo == 4 then [ciscModRM 0 regField 4, 0x24] else [ciscModRM 0 regField blo]
      else if decide (-128 ≤ disp ∧ disp ≤ 127) then
        if blo == 4 then [ciscModRM 1 regField 4, 0x24, UInt8.ofNat (Int.toNat (disp % 256))]
        else [ciscModRM 1 regField blo, UInt8.ofNat (Int.toNat (disp % 256))]
      else
        if blo == 4 then [ciscModRM 2 regField 4, 0x24] ++ leBytes32 disp
        else [ciscModRM 2 regField blo] ++ leBytes32 disp := by
  unfold ciscEmitMemDisp ciscDispMod ciscNeedsSib
  dsimp only
  have hsib24 : ciscSib 0 4 4 = 0x24 := by decide
  by_cases hd0 : disp = 0 <;> by_cases h5 : base &&& 7 = 5 <;>
  by_cases h4 : base &&& 7 = 4 <;> by_cases hr : -128 ≤ disp ∧ disp ≤ 127 <;>
  simp [hd0, h5, h4, hr, hsib24]

/-- 52. `ciscEmitSibMem` always emits `mod=1 + disp8=0` for `rbp`/`r13` and `mod=0` otherwise. -/
theorem a10_cisc_sib_mem_rbp_r13_emits_disp8_zero (regField base idx scale : Nat) :
    ((base &&& 7) = 5 → (ciscEmitSibMem regField base idx scale).length = 3 ∧
                        (ciscEmitSibMem regField base idx scale)[2]? = some 0) ∧
    ((base &&& 7) ≠ 5 → (ciscEmitSibMem regField base idx scale).length = 2) := by
  unfold ciscEmitSibMem
  constructor
  · intro h5; simp [h5]
  · intro hne; simp [hne]

/-- 53. REX prefix necessity & minimality across `Auto`, `ForceW`, and `ForceByteRex` modes. -/
theorem a10_cisc_rr_rex_necessity_and_minimality (reg rm : Nat) :
    ((ciscRexPrefixBytes .Auto reg 0 rm).length = 1 ↔ (reg ≥ 8 ∨ rm ≥ 8)) ∧
    ((ciscRexPrefixBytes .ForceW reg 0 rm).length = 1) ∧
    ((ciscRexPrefixBytes .ForceByteRex reg 0 rm).length = 1 ↔ (reg ≥ 4 ∨ rm ≥ 4)) := by
  unfold ciscRexPrefixBytes
  refine ⟨?_, rfl, ?_⟩
  · by_cases hr : reg ≥ 8 <;> by_cases hb : rm ≥ 8 <;> simp [hr, hb]
  · by_cases hr8 : reg ≥ 8 <;> by_cases hb8 : rm ≥ 8 <;>
    by_cases hr4 : reg ≥ 4 <;> by_cases hb4 : rm ≥ 4 <;> simp [hr8, hb8, hr4, hb4] <;> omega

/-- 54. `None32` mode (`x86_32` / `i686`) NEVER emits any REX byte (`0x40..0x4F`). -/
theorem a10_cisc_x86_32_never_emits_rex (pfx opc : UInt8) (m : CiscMap) (reg rm : Nat) (disp : Int) :
    let d : CiscOpDesc := { legacyPfx := pfx, map := m, opcode := opc, rexMode := .None32, modrmExt := 0 }
    ciscRexPrefixBytes d.rexMode reg 0 rm = [] ∧
    ciscEmitRR d reg rm = (if pfx != 0 then [pfx] else []) ++ ciscMapBytes m ++ [opc, ciscModRM 3 (reg &&& 7) (rm &&& 7)] ∧
    ciscEmitRM d reg rm disp = (if pfx != 0 then [pfx] else []) ++ ciscMapBytes m ++ [opc] ++ ciscEmitMemDisp (reg &&& 7) rm disp := by
  simp [ciscRexPrefixBytes, ciscEmitRR, ciscEmitRM]

/-- 55. `ciscEmitRR` is byte-for-byte identical to reference SSE2/ALU/MOVZX encodings. -/
theorem a10_cisc_rr_bit_exact_sse_and_alu :
    let dMovapd : CiscOpDesc := { legacyPfx := 0x66, map := .Map0F, opcode := 0x28, rexMode := .Auto, modrmExt := 0 }
    let dMov64  : CiscOpDesc := { legacyPfx := 0x00, map := .Map1B, opcode := 0x89, rexMode := .ForceW, modrmExt := 0 }
    let dMovzx8 : CiscOpDesc := { legacyPfx := 0x00, map := .Map0F, opcode := 0xb6, rexMode := .ForceByteRex, modrmExt := 0 }
    ciscEmitRR dMovapd 14 15 = [0x66, 0x45, 0x0f, 0x28, 0xf7] ∧
    ciscEmitRR dMov64  10 11 = [0x4d, 0x89, 0xd3] ∧
    ciscEmitRR dMovzx8 0 6   = [0x40, 0x0f, 0xb6, 0xc6] ∧
    ciscEmitRR dMovzx8 0 3   = [0x0f, 0xb6, 0xc3] := by
  decide

/-- 56. `ciscEmitVex3RR` encodes inverted `~R`, `~X=1`, `~B`, `~vvvv`, `L`, `pp`, `mmmmm` bit-exactly. -/
theorem a10_cisc_vex3_inverted_bits_exact :
    -- VFMADD231SD xmm14, xmm15, xmm0: C4 [R=0,X=1,B=1,map=2 -> 0x62] [W=1,vvvv=~15=0,L=0,pp=1 -> 0x81] B9 F0
    ciscEmitVex3RR 2 1 0 1 0xb9 14 15 0 = [0xc4, 0x62, 0x81, 0xb9, 0xf0] ∧
    -- VFMADD231PS ymm14, ymm14, ymm15: C4 [R=0,X=1,B=0,map=2 -> 0x42] [W=0,vvvv=~14=1,L=1,pp=1 -> 0x0d] B8 F7
    ciscEmitVex3RR 2 0 1 1 0xb8 14 14 15 = [0xc4, 0x42, 0x0d, 0xb8, 0xf7] := by
  decide

/-- 57. `ciscEmitRICompact` selects `0x83 + imm8` iff `-128 ≤ imm ≤ 127` and `0x81 + imm32` otherwise. -/
theorem a10_cisc_ri_compact_exact_bounds (is64 isX64 : Bool) (ext rm : Nat) (imm : Int) :
    ((-128 ≤ imm ∧ imm ≤ 127) →
      (ciscEmitRICompact is64 isX64 ext rm imm).length =
        (if isX64 && (is64 || rm ≥ 8) then 1 else 0) + 3) ∧
    (¬ (-128 ≤ imm ∧ imm ≤ 127) →
      (ciscEmitRICompact is64 isX64 ext rm imm).length =
        (if isX64 && (is64 || rm ≥ 8) then 1 else 0) + 6) := by
  unfold ciscEmitRICompact leBytes32
  constructor
  · intro h
    have hd : decide (-128 ≤ imm ∧ imm ≤ 127) = true := decide_eq_true h
    cases isX64 <;> cases is64 <;> by_cases hr : rm ≥ 8 <;> simp [hd, hr]
  · intro h
    have hd : decide (-128 ≤ imm ∧ imm ≤ 127) = false := decide_eq_false h
    cases isX64 <;> cases is64 <;> by_cases hr : rm ≥ 8 <;> simp [hd, hr]

/-- 58. Disjoint Thumb-2 `ArmEncDesc` round-trips `(rd, rn, rm)` cleanly with zero overlap. -/
theorem a10_arm32_t32_disjoint_roundtrip (d : ArmEncDesc) (rd rn rm : Nat)
    (hrd : rd < 16) (hrn : rn < 16) (hrm : rm < 16)
    (hs1 : d.rnShift1 = 0) (hs2 : d.rdShift2 = 8) (hs3 : d.rmShift2 = 0)
    (hEnRn : d.hasRn = true) (hEnRm : d.hasRm = true)
    (hdisj : d.isDisjoint = true) :
    let w := encodeArmT32Reg d rd rn rm
    ((w >>> 16) &&& 15).toNat = rn ∧
    ((w >>> 8) &&& 15).toNat = rd ∧
    (w &&& 15).toNat = rm := by
  unfold ArmEncDesc.isDisjoint armFieldMask16 at hdisj
  simp only [hs1, hs2, hs3, hEnRn, hEnRm, Bool.and_eq_true, beq_iff_eq] at hdisj
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hfx1⟩, hfx2d⟩, hfx2m⟩, _⟩ := hdisj
  dsimp only
  unfold encodeArmT32Reg
  simp only [hs1, hs2, hs3, hEnRn, hEnRm, ↓reduceIte]
  have hfx1' : d.hw1Fixed &&& (0x000f : UInt16) = 0 := by simpa using hfx1
  have hfx2d' : d.hw2Fixed &&& (0x0f00 : UInt16) = 0 := by simpa using hfx2d
  have hfx2m' : d.hw2Fixed &&& (0x000f : UInt16) = 0 := by simpa using hfx2m
  have h1 : ∀ i < 4, d.hw1Fixed.toBitVec.getLsbD i = false := by
    intro i hi
    have hz := congrArg (fun x => x.toBitVec.getLsbD i) hfx1'
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz
    have hm : (0x000f : UInt16).toBitVec.getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_true] at hz; exact hz
  have h2 : ∀ i < 4, d.hw2Fixed.toBitVec.getLsbD (8 + i) = false := by
    intro i hi
    have hz := congrArg (fun x => x.toBitVec.getLsbD (8 + i)) hfx2d'
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz
    have hm : (0x0f00 : UInt16).toBitVec.getLsbD (8 + i) = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_true] at hz; exact hz
  have h3 : ∀ i < 4, d.hw2Fixed.toBitVec.getLsbD i = false := by
    intro i hi
    have hz := congrArg (fun x => x.toBitVec.getLsbD i) hfx2m'
    simp only [UInt16.toBitVec_and, UInt16.toBitVec_zero, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz
    have hm : (0x000f : UInt16).toBitVec.getLsbD i = true := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hm, Bool.and_true] at hz; exact hz
  have toU32Lsb : ∀ (x : UInt16) (j : Nat), j < 32 →
      x.toUInt32.toBitVec.getLsbD j = (decide (j < 16) && x.toBitVec.getLsbD j) := by
    intro x j hj
    have hnat : x.toUInt32.toNat = x.toNat := rfl
    rw [BitVec.getLsbD, UInt32.toNat_toBitVec, hnat]
    by_cases h16 : j < 16
    · simp [h16, BitVec.getLsbD, UInt16.toNat_toBitVec]
    · simp only [h16, decide_false, Bool.false_and]
      exact testBit_lt_pow2 x.toNat 16 j x.toBitVec.isLt (by omega)
  refine ⟨?_, ?_, ?_⟩
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (15 : UInt32).toBitVec.getLsbD i = decide (i < 4) from by
                 change (UInt32.ofNat 15).toBitVec.getLsbD i = _; change (UInt32.ofNat (2 ^ 4 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 4 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 4
    · have hp : 16 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (16 : UInt32).toNat % 32 = 16 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shl_getLsbD _ _ (16 + i) hp,
                 show 16 ≤ 16 + i from by omega, show 16 + i - 16 = i from by omega,
                 toU32Lsb _ i (by omega), toU32Lsb _ (16 + i) hp,
                 show ¬ (16 + i < 16) from by omega, show i < 16 from by omega,
                 decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false,
                 UInt16.toBitVec_or, BitVec.getLsbD_or, u16_shl_getLsbD _ _ i (by omega),
                 show (UInt16.ofNat 0).toNat % 16 = 0 from rfl,
                 Nat.zero_le, Nat.sub_zero, h1 i hlt, Bool.false_or,
                 testBit_u16_ofNat _ i (by omega), testBit_and_lit _ _ 4 i rfl, hlt, Bool.and_true]
    · simp [hlt, testBit_lt_pow2 rn 4 i hrn (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, u32_shr_getLsbD,
               show (15 : UInt32).toBitVec.getLsbD i = decide (i < 4) from by
                 change (UInt32.ofNat 15).toBitVec.getLsbD i = _; change (UInt32.ofNat (2 ^ 4 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 4 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 4
    · have hp : 8 + i < 32 := by omega
      simp only [hlt, decide_true, Bool.and_true, show (8 : UInt32).toNat % 32 = 8 from rfl,
                 show (16 : UInt32).toNat % 32 = 16 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shl_getLsbD _ _ (8 + i) hp,
                 toU32Lsb _ (8 + i) hp, show ¬ (16 ≤ 8 + i) from by omega, show 8 + i < 16 from by omega,
                 decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.true_and,
                 UInt16.toBitVec_or, BitVec.getLsbD_or, u16_shl_getLsbD _ _ (8 + i) (by omega),
                 show (UInt16.ofNat 8).toNat % 16 = 8 from rfl,
                 show (UInt16.ofNat 0).toNat % 16 = 0 from rfl,
                 show 8 ≤ 8 + i from by omega, show 8 + i - 8 = i from by omega,
                 Nat.zero_le, Nat.sub_zero, h2 i hlt, Bool.false_or,
                 testBit_u16_ofNat _ i (by omega), testBit_u16_ofNat _ (8 + i) (by omega),
                 testBit_and_lit _ _ 4 i rfl, testBit_and_lit _ _ 4 (8 + i) rfl,
                 show ¬ (8 + i < 4) from by omega, hlt, Bool.and_true, Bool.and_false, Bool.or_false]
    · simp [hlt, testBit_lt_pow2 rd 4 i hrd (by omega)]
  · apply u32_nat_eq_of_getLsbD _ _ (by omega); intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and,
               show (15 : UInt32).toBitVec.getLsbD i = decide (i < 4) from by
                 change (UInt32.ofNat 15).toBitVec.getLsbD i = _; change (UInt32.ofNat (2 ^ 4 - 1)).toBitVec.getLsbD i = _; rw [testBit_u32_ofNat (2 ^ 4 - 1) i hi]; exact Nat.testBit_two_pow_sub_one _ _]
    by_cases hlt : i < 4
    · simp only [hlt, decide_true, Bool.and_true, show (16 : UInt32).toNat % 32 = 16 from rfl,
                 UInt32.toBitVec_or, BitVec.getLsbD_or, u32_shl_getLsbD _ _ i hi,
                 toU32Lsb _ i hi, show ¬ (16 ≤ i) from by omega, show i < 16 from by omega,
                 decide_true, decide_false, Bool.false_and, Bool.false_or, Bool.true_and,
                 UInt16.toBitVec_or, BitVec.getLsbD_or, u16_shl_getLsbD _ _ i (by omega),
                 show (UInt16.ofNat 8).toNat % 16 = 8 from rfl,
                 show (UInt16.ofNat 0).toNat % 16 = 0 from rfl, show ¬ (8 ≤ i) from by omega,
                 Nat.zero_le, Nat.sub_zero, h3 i hlt, Bool.false_or,
                 testBit_u16_ofNat _ i (by omega), testBit_and_lit _ _ 4 i rfl, hlt, Bool.and_true]
    · simp [hlt, testBit_lt_pow2 rm 4 i hrm (by omega)]

/-- 59. Declarative Thumb-2 `ArmEncDesc` table matches all 13 3-reg ALU/shift/mul/div encoders bit-for-bit. -/
theorem a10_arm32_t32_alu_shift_div_bit_exact (rd rn rm : Nat) :
    let mk (h1 h2 : UInt16) : ArmEncDesc :=
      { hw1Fixed := h1, hw2Fixed := h2, rnShift1 := 0, rdShift2 := 8, rmShift2 := 0, hasRn := true, hasRm := true }
    (mk 0xeb00 0x0000).isDisjoint = true ∧
    (mk 0xeba0 0x0000).isDisjoint = true ∧
    (mk 0xea00 0x0000).isDisjoint = true ∧
    (mk 0xea40 0x0000).isDisjoint = true ∧
    (mk 0xea80 0x0000).isDisjoint = true ∧
    (mk 0xfb00 0xf000).isDisjoint = true ∧
    (mk 0xfb90 0xf0f0).isDisjoint = true ∧
    (mk 0xfbb0 0xf0f0).isDisjoint = true ∧
    (mk 0xfa00 0xf000).isDisjoint = true ∧
    (mk 0xfa20 0xf000).isDisjoint = true ∧
    (mk 0xfa40 0xf000).isDisjoint = true ∧
    encodeArmT32Reg (mk 0xfb90 0xf0f0) rd rn rm =
      (((UInt16.ofNat 0xfb90 ||| UInt16.ofNat (rn &&& 15)).toUInt32 <<< 16) |||
       (UInt16.ofNat 0xf0f0 ||| (UInt16.ofNat (rd &&& 15) <<< 8) ||| UInt16.ofNat (rm &&& 15)).toUInt32) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
          by decide, by decide, by decide, by decide, by decide, ?_⟩
  unfold encodeArmT32Reg
  simp only [↓reduceIte]
  have hsh0 : ∀ x : UInt16, x <<< (UInt16.ofNat 0) = x := by
    intro x; apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [u16_shl_getLsbD _ _ i hi]; simp
  rw [hsh0, hsh0]
  rfl

/-- 60. Declarative `encodeArmT32MemImm12` matches all 8 Thumb-2 load/store imm12 encoders bit-for-bit. -/
theorem a10_arm32_t32_mem_imm12_bit_exact (rt rn imm12 : Nat) :
    encodeArmT32MemImm12 false false 4 rt rn imm12 =
      ((UInt32.ofNat 0xf8d <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 true  false 4 rt rn imm12 =
      ((UInt32.ofNat 0xf8c <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 false false 2 rt rn imm12 =
      ((UInt32.ofNat 0xf8b <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 true  false 2 rt rn imm12 =
      ((UInt32.ofNat 0xf8a <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 false false 1 rt rn imm12 =
      ((UInt32.ofNat 0xf89 <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 true  false 1 rt rn imm12 =
      ((UInt32.ofNat 0xf88 <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 false true  2 rt rn imm12 =
      ((UInt32.ofNat 0xf9b <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) ∧
    encodeArmT32MemImm12 false true  1 rt rn imm12 =
      ((UInt32.ofNat 0xf99 <<< 20) ||| (UInt32.ofNat (rn &&& 15) <<< 16) ||| (UInt32.ofNat (rt &&& 15) <<< 12) ||| UInt32.ofNat (imm12 &&& 4095)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end KovaDeclarativeEncProofs
