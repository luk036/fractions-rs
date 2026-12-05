//! Extended fraction interface.
//!
//! This module mirrors the C++ `fractions/extfractions.hpp` header. In the C++
//! project `ExtFraction` is a lighter-weight fraction type; in Rust the same
//! behaviour is provided by [`Fraction`], so `ExtFraction` is a transparent
//! alias.
//!
//! ```
//! use fractions::extfractions::{ExtFraction, lcm};
//!
//! let a = ExtFraction::new(1, 2);
//! let b = ExtFraction::new(1, 3);
//! assert_eq!(a + b, ExtFraction::new(5, 6));
//! assert_eq!(lcm(12, 8), 24);
//! ```

pub use crate::fractions::{
    abs, const_abs, const_gcd, gcd, gcd_recur, lcm, Fraction, ParseFractionError,
};

/// Extended fraction type.
///
/// This is an alias for [`Fraction`], provided to mirror the C++ `ExtFraction`
/// type name.
pub type ExtFraction<T> = Fraction<T>;
