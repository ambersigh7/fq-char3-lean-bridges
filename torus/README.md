# Orbit correlation and exact finite checks

Let K have q elements, characteristic 3, and ψ be a nontrivial additive character. Write

```text
T(k) = Σ_{s,t ≠ 0} ψ(k/(s²t) + s + t).
```

[OrbitReduction](../OrbitReduction.lean) shows that coefficients (κ,a,b) with ab ≠ 0 reduce to k = κa²b. Swapping the denominator exponents exchanges a and b. The finite computation uses the additive character given by the absolute trace to F₃. The Lean moment and energy theorems allow **every** nontrivial additive character.

## Exact moment and operator formulas

For a ≠ 0 let r(a) count the square roots of a. [OrbitMoment](../OrbitMoment.lean) proves

```text
Σ_{k ≠ 0} T(k) = −1
Σ_{k ≠ 0} T(k) conjugate(T(ak)) = q²(q·1[a=1] − r(a)) − q − 1
Σ_{k ≠ 0} |T(k)|² = q³ − 2q² − q − 1.
```

The change of variables r = s²t writes T as a Fourier transform of H(r) = Σ_{s ≠ 0} ψ(s + r/s²) with inverse frequencies. Apply orthogonality twice. The last surviving pairs have ratio u with u² = a. This proof does not invoke the nondegenerate torus estimate.

Write Mw(k) = Σₐ w(a)T(ak), Dw(a) = Σᵤ w(au²), E(w) = Σₐ |w(a)|², with all indices nonzero. [OrbitEnergy](../OrbitEnergy.lean) proves

```text
E(Mw) = q³ E(w) − q² E(Dw)/(q−1) − (q+1) |Σₐ w(a)|².
```

The code clears the denominator. [SharpEnergy](../SharpEnergy.lean) gives equality in the upper bound q³ E(w) for a nonzero difference of point masses within one square class when q > 3. The exact operator norm is therefore q^(3/2). The same file proves that fewer than q/16 parameters can exceed 4q. For q ≤ 18, the second moment alone proves the pointwise 4q bound. The general pointwise bound for larger fields remains an input.

## A near-extremum

At q = 3¹² = 531441 use the basis of powers of T with T¹² = 1 + 2T + T² + T³ + T⁴ and k = T^163520 of order 13. [direct.c](direct.c) verifies that every nonzero element appears exactly once in the power cycle. It computes traces from the diagonal of each multiplication matrix, then counts all 282,428,473,600 ordered pairs. The three trace counts in [direct.txt](direct.txt) are 94,144,239,766, 94,142,116,917 and 94,142,116,917. Their difference gives **2,122,849**, i.e. 3.9945149132… times q, only 2,915 below 4q. This finite example rules out a uniform constant of 3.99. It does not prove optimality of 4.

## Reproduction

Run in this folder with Python 3.10+ and GCC or Clang with 128-bit integers. The default enumeration up to m = 17 uses approximately 2.3 GB of peak memory. The last direct check is independent and takes longer.

```sh
python3 -B generators.py
cc -O3 -std=c11 orbits.c -o orbits
cc -O3 -std=c11 direct.c -o direct
for m in $(seq 1 17); do ./orbits "$m" || exit 1; done
./direct
```

Compare lines with [orbits.csv](orbits.csv). The Windows run used the Clang bundled with Lean 4.36 and `-DLEAN_MINGW` for the C library declarations. Each table row reports the first maximizing and minimizing exponents and a noncryptographic 64-bit rolling checksum. A relation number encodes the coefficients of T^m in base 3, low degree first. [generators.py](generators.py) checks the order 3^m−1 in the quotient. This exhibits that many distinct units and thus a field.

## Why one modulus suffices

Let L = q−1, g be the primitive element and ζ a primitive cube root. The sequence Aᵢ = ζ^Tr(gⁱ) is generated via Newton sums and then the polynomial recurrence. If k = gʲ, the term indexed by s = gⁱ, t = gᵘ has value Aᵢ Aᵘ A_{j−2i−u}. Thus the cyclic coefficient of index j in A(z²)A(z)² modulo zᴸ−1 is the desired sum.

[orbits.c](orbits.c) computes this product over the prime field of order 3221225473 using an exact number theoretic transform. It checks primality by trial division and the generator order by the prime factors 2 and 3. [IntegralOrbit](../IntegralOrbit.lean) proves that sign pairing lifts the complex sum and any finite-field realization with the same character kernel to the same integer. [LiftCertificate](../LiftCertificate.lean) proves that the centered lifts are exact if their sum of squares equals q³−2q²−q−1. Indeed every different representative in any residue class has strictly larger absolute value. This argument uses no prior bound on |T|.

The executable checks that moment, the first moment, Frobenius invariance, nine multiplicative shifts, the 4q threshold, and direct double sums for every parameter through m = 5. The 17 rows cover 193,710,226 nonzero parameters. The C implementation and its output are computational evidence. The Lean proofs cover the mathematical identities and the lifting criterion. They do not certify the C compiler or verify the table in the kernel.
