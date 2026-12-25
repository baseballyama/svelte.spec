/-
  Annex D.7 (SvelteSSR), package 18-ssr-hydration-01: the CSP hash of a script text
  (api.hydratable.csp.hash, sec-hydratable-csp): the String `sha256-` followed by the base64
  encoding of the SHA-256 digest of the UTF-8 encoding of the text.

  The digest is a parameter of the models (`cspHash digest`), so that the theorems hold for the
  function of FIPS 180-4 and for any other. `sha256` is that function as `svelte-model` runs it,
  written from the text of FIPS 180-4 and checked here against its test vectors, and by the
  generator of the tests against `node:crypto`. `base64` is the encoding of
  [RFC 4648 §4](https://www.rfc-editor.org/rfc/rfc4648#section-4), and `unbase64_base64` proves
  that it loses nothing: decoding gives back the bytes.
-/
namespace SvelteSSR.Pkg18SsrHydration01

/-! ## Base64 -/

/-- The alphabet of base64 (RFC 4648 §4, Table 1). -/
def alphabet : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

/-- The character of a 6-bit group (RFC 4648 §4). -/
def digit (n : Nat) : Char := alphabet[n]?.getD '='

/-- The base64 encoding of a list of bytes (RFC 4648 §4): each 24-bit group is four characters,
    and a final group of 8 or 16 bits is padded with `=`. -/
def base64L : List UInt8 → List Char
  | [] => []
  | [a] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16), '=', '=']
  | [a, b] => [digit (a.toNat / 4), digit (a.toNat % 4 * 16 + b.toNat / 16),
      digit (b.toNat % 16 * 4), '=']
  | a :: b :: c :: rest =>
    digit (a.toNat / 4) :: digit (a.toNat % 4 * 16 + b.toNat / 16) ::
      digit (b.toNat % 16 * 4 + c.toNat / 64) :: digit (c.toNat % 64) :: base64L rest

/-- `base64L` as a String (api.hydratable.csp.hash). -/
def base64 (bs : List UInt8) : String := String.ofList (base64L bs)

/-- The 6-bit group of a character of the alphabet (RFC 4648 §4). -/
def undigit (c : Char) : Nat := alphabet.idxOf c

/-- The decoding of base64 (RFC 4648 §4), for texts that `base64L` writes. -/
def unbase64L : List Char → List UInt8
  | a :: b :: c :: d :: rest =>
    let x := undigit a
    let y := undigit b
    let z := undigit c
    let w := undigit d
    if c = '=' then [UInt8.ofNat (x * 4 + y / 16)]
    else if d = '=' then [UInt8.ofNat (x * 4 + y / 16), UInt8.ofNat (y % 16 * 16 + z / 4)]
    else UInt8.ofNat (x * 4 + y / 16) :: UInt8.ofNat (y % 16 * 16 + z / 4) ::
      UInt8.ofNat (z % 4 * 64 + w) :: unbase64L rest
  | _ => []

set_option maxRecDepth 4000 in
theorem undigit_digit (n : Nat) (h : n < 64) : undigit (digit n) = n := by
  have : ∀ n : Fin 64, undigit (digit n.1) = n.1 := by decide
  exact this ⟨n, h⟩

set_option maxRecDepth 4000 in
theorem digit_ne_pad (n : Nat) (h : n < 64) : digit n ≠ '=' := by
  have : ∀ n : Fin 64, digit n.1 ≠ '=' := by decide
  exact this ⟨n, h⟩

theorem ofNat_eq (a : UInt8) (n : Nat) (h : n = a.toNat) : UInt8.ofNat n = a := by
  subst h; exact UInt8.ofNat_toNat

/-- **Base64 loses nothing** (api.hydratable.csp.hash, RFC 4648 §4): decoding the encoding of a
    list of bytes gives the bytes. -/
theorem unbase64_base64 : ∀ (bs : List UInt8), unbase64L (base64L bs) = bs
  | [] => rfl
  | [a] => by
    have ha := a.toNat_lt
    simp only [base64L, unbase64L, ite_true]
    rw [undigit_digit _ (by omega), undigit_digit _ (by omega)]
    exact congrArg (· :: []) (ofNat_eq a _ (by omega))
  | [a, b] => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    simp only [base64L, unbase64L, ite_true]
    rw [ite_eq_right (digit_ne_pad _ (by omega)), undigit_digit _ (by omega), undigit_digit _ (by omega),
      undigit_digit _ (by omega)]
    rw [ofNat_eq a _ (by omega), ofNat_eq b _ (by omega)]
  | a :: b :: c :: rest => by
    have ha := a.toNat_lt
    have hb := b.toNat_lt
    have hc := c.toNat_lt
    simp only [base64L, unbase64L]
    rw [ite_eq_right (digit_ne_pad _ (by omega)), ite_eq_right (digit_ne_pad _ (by omega)),
      undigit_digit _ (by omega), undigit_digit _ (by omega), undigit_digit _ (by omega),
      undigit_digit _ (by omega), unbase64_base64 rest]
    rw [ofNat_eq a _ (by omega), ofNat_eq b _ (by omega), ofNat_eq c _ (by omega)]

/-! ## The CSP hash -/

/-- The CSP hash source of a script text (api.hydratable.csp.hash, sec-hydratable-csp), for the
    digest function `digest` (SHA-256 of FIPS 180-4): `sha256-` followed by the base64 encoding
    of the digest of the UTF-8 encoding of the text. -/
def cspHash (digest : List UInt8 → List UInt8) (text : String) : String :=
  "sha256-" ++ base64 (digest text.toUTF8.toList)

/-! ## SHA-256 -/

/-- The first 32 bits of the fractional parts of the cube roots of the first 64 primes
    (FIPS 180-4 §4.2.2). -/
def shaK : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The initial hash value (FIPS 180-4 §5.3.3). -/
def shaH0 : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- The rotation to the right by `n` bits (FIPS 180-4 §3.2). -/
def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))

/-- The four bytes of a word, most significant first (FIPS 180-4 §3.1). -/
def wordBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- The padded message (FIPS 180-4 §5.1.1): the bit 1, zeros, and the length in bits as 64 bits. -/
def shaPad (msg : List UInt8) : List UInt8 :=
  let l := msg.length
  let zeros := (119 - l % 64) % 64
  let bits := l * 8
  msg ++ 0x80 :: List.replicate zeros 0 ++
    wordBytes (UInt32.ofNat (bits / 4294967296)) ++ wordBytes (UInt32.ofNat bits)

/-- The words of a list of bytes (FIPS 180-4 §5.2.1). -/
def shaWords : List UInt8 → List UInt32
  | a :: b :: c :: d :: rest =>
    ((a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32) :: shaWords rest
  | _ => []

/-- The message schedule of a block (FIPS 180-4 §6.2.2 step 1). -/
def shaSchedule (block : List UInt32) : Array UInt32 :=
  (List.range 48).foldl (fun w _ =>
    let t := w.size
    let x := w.getD (t - 15) 0
    let y := w.getD (t - 2) 0
    let s0 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
    let s1 := rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)
    w.push (s1 + w.getD (t - 7) 0 + s0 + w.getD (t - 16) 0)) block.toArray

/-- The hash value after a block (FIPS 180-4 §6.2.2 steps 2 to 4). -/
def shaBlock (h : Array UInt32) (block : List UInt32) : Array UInt32 :=
  let w := shaSchedule block
  let r := (List.range 64).foldl (fun (s : Array UInt32) t =>
    let a := s.getD 0 0
    let b := s.getD 1 0
    let c := s.getD 2 0
    let e := s.getD 4 0
    let f := s.getD 5 0
    let g := s.getD 6 0
    let t1 := s.getD 7 0 + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ (~~~e &&& g)) +
      shaK.getD t 0 + w.getD t 0
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    #[t1 + t2, a, b, c, s.getD 3 0 + t1, e, f, g]) h
  (List.range 8).map (fun i => h.getD i 0 + r.getD i 0) |>.toArray

/-- The blocks of a list of words (FIPS 180-4 §5.2.1), at most `n`. -/
def shaBlocks : Nat → List UInt32 → List (List UInt32)
  | 0, _ => []
  | n + 1, ws => if ws.isEmpty then [] else ws.take 16 :: shaBlocks n (ws.drop 16)

/-- The SHA-256 digest of a list of bytes (FIPS 180-4 §6.2). -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let ws := shaWords (shaPad msg)
  ((shaBlocks ws.length ws).foldl shaBlock shaH0).toList.flatMap wordBytes

-- the test vectors of RFC 4648 §10 for base64
#guard ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (fun s => base64 s.toUTF8.toList) =
  ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]
-- the examples of FIPS 180-4 (one block and two blocks), and texts of more than one byte per character
#guard cspHash sha256 "abc" = "sha256-ungWv48Bz+pBQUDeXa4iI7ADYaOWF3qctBD/YfIAFa0="
#guard cspHash sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" =
  "sha256-JI1qYdIGOLjlwCaTDD5gOaM85Flk/yFn9uzt1BnbBsE="
#guard cspHash sha256 "" = "sha256-47DEQpj8HBSa+/TImW+5JCeuQeRkm5NMpJWZG3hSuFU="
#guard cspHash sha256 (String.join (List.replicate 20 "é漢😀")) =
  "sha256-xGKxoIyTQ2d5jqMHSytcSJW/4Azt4r3Bq5LTCwyKJL0="

end SvelteSSR.Pkg18SsrHydration01
