//! Python-compatible fraction interface.
//!
//! This module mirrors the C++ `fractions/pyfractions.hpp` header, which is a
//! C++ port of Python's [`fractions.Fraction`](https://docs.python.org/3/library/fractions.html).
//!
//! The Python-style methods (`numerator`, `denominator`, `as_integer_ratio`,
//! `is_integer`, `to_int`, `floor`, `ceil`, `round`, `to_double`, `to_float`,
//! `pow`, `floor_div`, and `%`) are implemented on [`Fraction`] itself, so this
//! module simply re-exports the type under the Python-facing names.
//!
//! Unlike the C++ port, the Rust type also retains the special values used by
//! the core [`Fraction`] implementation: `n/0` is infinity and `0/0` is NaN
//! instead of throwing an exception.
//!
//! ```
//! use fractions::pyfractions::{Fraction, PyFraction};
//!
//! let f = Fraction::new(6, 8);
//! assert_eq!(f.numerator(), &3);
//! assert_eq!(f.denominator(), &4);
//! assert!(!f.is_integer());
//! assert_eq!(f.as_integer_ratio(), (3, 4));
//!
//! let g: PyFraction<i32> = PyFraction::new(7, 3);
//! assert_eq!(g.to_int(), 2);
//! ```

pub use crate::fractions::{Fraction, ParseFractionError};

/// Alias for [`Fraction`] emphasising the Python-compatible interface.
pub type PyFraction<T> = Fraction<T>;
