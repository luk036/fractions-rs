# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- Ported the remaining functionality of the sibling `fractions-cpp` project:
  - Free functions `gcd_recur`, `gcd`, `lcm` and `abs` (mirroring
    `fractions.hpp` / `extfractions.hpp`).
  - `ExtFraction<T>` and `PyFraction<T>` aliases plus `extfractions` and
    `pyfractions` modules.
  - Python-compatible accessors `numerator`, `denominator`,
    `as_integer_ratio`, `is_integer` and `is_finite`.
  - Explicit `is_positive`, `is_negative`, `signum` and inherent `inv`.
  - `Display` formatting (`"3/4"`, `"inf"`, `"nan"`, and `"{:#}"` for the C++
    `(3/4)` stream form) and `FromStr` parsing (`"3/4"`, `"5"`, `"inf"`,
    `"nan"`).
  - `increment` / `decrement` (Rust equivalents of C++ `++` / `--`).
  - `pow`, `floor`, `ceil`, `round`, `round_to`, `trunc`, `fract`, `to_int`,
    `floor_div`, `to_double` and `to_float`.
  - `Rem` / `RemAssign` operators for fraction modulo.
  - `i128` and `isize` scalar comparison support.
