# ➗ fractions-rs

[![Crates.io](https://img.shields.io/crates/v/fractions-rs.svg)](https://crates.io/crates/fractions-rs)
[![Docs.rs](https://docs.rs/fractions-rs/badge.svg)](https://docs.rs/fractions-rs)
[![CI](https://github.com/luk036/fractions-rs/workflows/CI/badge.svg)](https://github.com/luk036/fractions-rs/actions)
[![codecov](https://codecov.io/gh/luk036/fractions-rs/branch/main/graph/badge.svg?token=txcnTQXxiC)](https://codecov.io/gh/luk036/fractions-rs)

A generic fraction (rational number) library for Rust. This crate is a port of
the sibling [fractions-cpp](https://github.com/luk036/fractions-cpp) project and
provides the same core `Fraction`, `ExtFraction` and Python-compatible
`pyfractions` interfaces:

- Exact rational arithmetic with automatic normalization.
- Zero-denominator special values: `n/0` is infinity and `0/0` is NaN.
- Comparisons, `cross`, `abs`, `signum`, `inv`, `pow`, `floor_div` and `%`.
- Python-style helpers: `numerator`, `denominator`, `as_integer_ratio`,
  `is_integer`, `to_int`, `floor`, `ceil`, `round`, `to_double` and `to_float`.
- `Display` (`"3/4"`, `"inf"`, `"nan"`; `"{:#}"` renders the C++ `(3/4)` form)
  and `FromStr` parsing.
- Free `gcd`, `gcd_recur`, `lcm` and `abs` functions.
- `no_std` support with optional `std`, `num-bigint` and `serde` features.

## 🛠️ Installation

### 📦 Cargo

Add this to your `Cargo.toml`:

```toml
[dependencies]
fractions-rs = "0.1"
```

## 📜 License

Licensed under either of

- Apache License, Version 2.0
  ([LICENSE-APACHE](LICENSE-APACHE) or http://www.apache.org/licenses/LICENSE-2.0)
- MIT license
  ([LICENSE-MIT](LICENSE-MIT) or http://opensource.org/licenses/MIT)

at your option.

## 🤝 Contribution

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in the work by you, as defined in the Apache-2.0 license, shall be
dual licensed as above, without any additional terms or conditions.

See [CONTRIBUTING.md](CONTRIBUTING.md).
