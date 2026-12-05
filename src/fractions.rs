#![allow(unused_imports)]
#![allow(dead_code)]

// use core::iter::{Product, Sum};
use core::ops::{Add, Div, Mul, Neg, Rem, Sub};
use core::ops::{AddAssign, DivAssign, MulAssign, RemAssign, SubAssign};

use core::str::FromStr;

// Re-export `num_integer::gcd` so the C++ `gcd` free function is available as
// `fractions::gcd` (mirroring `fractions::gcd` in `fractions.hpp`).
pub use num_integer::gcd;
use num_integer::Integer;
use num_traits::{Inv, Num, NumAssign, One, Signed, ToPrimitive, Zero};
// #[cfg(feature = "std")]
// use std::error::Error;
use core::cmp::Ordering;
use core::convert::TryFrom;
use core::mem; // for swap

use core::fmt;
use core::fmt::{Binary, Display, Formatter, LowerExp, LowerHex, Octal, UpperExp, UpperHex};
use core::hash::{Hash, Hasher};

// #[inline]
// pub const fn const_abs2<T>(a: T) -> T
// where T: Integer + Neg<Output = T> + Zero + ~const std::cmp::PartialOrd,
// {
//     if a < Zero::zero() { -a } else { a }
// }

/// The function `const_abs` returns the absolute value of an integer.
///
/// $$ |x| = \begin{cases} x & \text{if } x \ge 0 \\ -x & \text{if } x < 0 \end{cases} $$
///
/// Arguments:
///
/// * `val`: The parameter `val` is of type `T`, which means it is an integer.
///
/// Returns:
///
/// The function `const_abs` returns the absolute value of the input `val`.
///
/// # Examples
///
/// ```
/// use fractions::const_abs;
///
/// assert_eq!(const_abs(-10), 10);
/// assert_eq!(const_abs(10), 10);
/// ```
#[inline]
pub fn const_abs<T: Integer>(val: T) -> T {
    if val < Zero::zero() {
        T::zero() - val
    } else {
        val
    }
}

/// Calculates the greatest common divisor (GCD) of two integers using recursion.
///
/// $$ \gcd(a, b) = \begin{cases} |a| & \text{if } b = 0 \\ \gcd(b, a \bmod b) & \text{otherwise} \end{cases} $$
///
/// This is the recursive Euclid algorithm and is the counterpart of the C++
/// `gcd_recur` free function. It is also used internally by [`const_gcd`].
///
/// Arguments:
///
/// * `val_a`: An integer representing the first number for which we want to find the greatest common
///   divisor (GCD).
/// * `val_b`: The parameter `val_b` represents the second number in the pair for which we want to find the
///   greatest common divisor (GCD).
///
/// Returns:
///
/// The function `gcd_recur` returns the greatest common divisor (GCD) of the two input integers `val_a` and
/// `val_b`.
///
/// # Examples
///
/// ```
/// use fractions::gcd_recur;
///
/// assert_eq!(gcd_recur(12, 8), 4);
/// assert_eq!(gcd_recur(0, 8), 8);
/// assert_eq!(gcd_recur(-12, 8), 4);
/// ```
#[inline]
pub fn gcd_recur<T: Integer + Copy>(val_a: T, val_b: T) -> T {
    if val_b == Zero::zero() {
        const_abs(val_a)
    } else {
        gcd_recur(val_b, val_a % val_b)
    }
}

/// The function `const_gcd` calculates the greatest common divisor (GCD) of two integers using
/// recursion.
///
/// $$ \gcd(a, b) = \gcd(|a|, |b|),\quad \gcd(a, 0) = |a| $$
///
/// Arguments:
///
/// * `val_a`: The parameter `val_a` represents the first integer for which we want to find the greatest common
///   divisor (GCD).
/// * `val_b`: The parameter `val_b` represents the second number for which we want to find the greatest common
///   divisor (GCD).
///
/// Returns:
///
/// The function `const_gcd` returns a value of type `T`, which represents the greatest common divisor of the
/// two input integers `val_a` and `val_b`.
///
/// # Examples
///
/// ```
/// use fractions::const_gcd;
///
/// assert_eq!(const_gcd(30, -40), 10);
/// assert_eq!(const_gcd(30, 40), 10);
/// ```
#[inline]
pub fn const_gcd<T: Integer + Copy>(val_a: T, val_b: T) -> T {
    if val_a == Zero::zero() {
        const_abs(val_b)
    } else {
        gcd_recur(val_a, val_b)
    }
}

/// Returns the absolute value of an integer.
///
/// This is the Rust counterpart of the C++ `fractions::abs` free function.
///
/// # Examples
///
/// ```
/// use fractions::abs;
///
/// assert_eq!(abs(-10), 10);
/// assert_eq!(abs(10), 10);
/// assert_eq!(abs(0), 0);
/// ```
#[inline]
pub fn abs<T: Integer>(val: T) -> T {
    const_abs(val)
}

/// Computes the least common multiple of two integers.
///
/// Uses the formula `lcm(a, b) = (|a| / gcd(a, b)) * |b|`.
/// `lcm` returns zero when either argument is zero.
///
/// # Examples
///
/// ```
/// use fractions::lcm;
///
/// assert_eq!(lcm(12, 8), 24);
/// assert_eq!(lcm(0, 8), 0);
/// assert_eq!(lcm(-12, 8), 24);
/// ```
#[inline]
pub fn lcm<T: Integer + Copy>(val_a: T, val_b: T) -> T {
    if val_a.is_zero() || val_b.is_zero() {
        return T::zero();
    }
    let a = const_abs(val_a);
    let b = const_abs(val_b);
    (a / const_gcd(a, b)) * b
}

/// A generic fraction struct that represents a rational number as a numerator and denominator.
///
/// # Examples
///
/// ```
/// use fractions::Fraction;
///
/// let f = Fraction::new(1, 2); // represents 1/2
/// assert_eq!(f.numer(), &1);
/// assert_eq!(f.denom(), &2);
/// ```
#[derive(PartialEq, Eq, Copy, Clone, Hash, Debug)]
#[allow(missing_docs)]
pub struct Fraction<T = i64> {
    /// numerator portion of the Fraction object
    pub numer: T,
    /// denominator portion of the Fraction object
    pub denom: T,
}

/// These method are `const` for Rust 1.31 and later.
impl<T> Fraction<T> {
    /// Creates a `Fraction` without checking for `denom == 0` or reducing.
    ///
    /// **There are several methods that will panic if used on a `Fraction` with
    /// `denom == 0`.**
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new_raw(10, 2); // 5/1
    /// assert_eq!(f.numer(), &10);
    /// assert_eq!(f.denom(), &2);
    /// ```
    #[inline]
    pub const fn new_raw(num: T, den: T) -> Fraction<T> {
        Fraction {
            numer: num,
            denom: den,
        }
    }

    /// Creates a `Fraction` from a numerator and denominator without normalizing.
    ///
    /// This is an alias for [`Fraction::new_raw`] matching the C++ API
    /// (`Fraction::from_raw`).
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::from_raw(10, 2);
    /// assert_eq!(f.numer(), &10);
    /// assert_eq!(f.denom(), &2);
    /// ```
    #[inline]
    pub const fn from_raw(num: T, den: T) -> Fraction<T> {
        Fraction::new_raw(num, den)
    }

    /// Gets an immutable reference to the numerator.
    #[inline]
    pub const fn numer(&self) -> &T {
        &self.numer
    }

    /// Gets an immutable reference to the denominator.
    #[inline]
    pub const fn denom(&self) -> &T {
        &self.denom
    }

    /// Gets an immutable reference to the numerator.
    ///
    /// Alias for [`Fraction::numer`] matching Python's `Fraction.numerator`.
    #[inline]
    pub const fn numerator(&self) -> &T {
        &self.numer
    }

    /// Gets an immutable reference to the denominator.
    ///
    /// Alias for [`Fraction::denom`] matching Python's `Fraction.denominator`.
    #[inline]
    pub const fn denominator(&self) -> &T {
        &self.denom
    }
}

impl<T: Copy> Fraction<T> {
    /// Returns the numerator and denominator as a tuple.
    ///
    /// Mirrors Python's `Fraction.as_integer_ratio()`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(6, 8).as_integer_ratio(), (3, 4));
    /// ```
    #[inline]
    pub fn as_integer_ratio(&self) -> (T, T) {
        (self.numer, self.denom)
    }
}

// Constants
impl<T: Clone + Integer> Fraction<T> {
    /// Creates a `Fraction` with a numerator of 0 and a denominator of 1.
    /// This represents the number zero as a fraction.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f: Fraction<i32> = Fraction::zero();
    /// assert!(f.is_zero());
    /// assert_eq!(f.numer(), &0);
    /// assert_eq!(f.denom(), &1);
    /// ```
    #[inline]
    pub fn zero() -> Fraction<T> {
        Fraction::new_raw(Zero::zero(), One::one())
    }

    /// Checks if the fraction is equal to zero.
    ///
    /// Returns `true` if the numerator is zero and the denominator is non-zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f: Fraction<i32> = Fraction::zero();
    /// assert!(f.is_zero());
    ///
    /// let f = Fraction::new(0, 5);
    /// assert!(f.is_zero());
    ///
    /// let f = Fraction::new(1, 5);
    /// assert!(!f.is_zero());
    /// ```
    #[inline]
    pub fn is_zero(&self) -> bool {
        self.numer.is_zero() && !self.denom.is_zero()
    }

    /// Checks whether this fraction is finite (its denominator is non-zero).
    ///
    /// Infinity (`n/0`, `n != 0`) and NaN (`0/0`) are not finite.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert!(Fraction::new(1, 2).is_finite());
    /// assert!(!Fraction::new(1, 0).is_finite());
    /// ```
    #[inline]
    pub fn is_finite(&self) -> bool {
        !self.denom.is_zero()
    }

    /// Checks whether this fraction is an integer (its denominator is one).
    ///
    /// Mirrors Python's `Fraction.is_integer()`. Note that `0/0` (NaN) and
    /// `n/0` (infinity) are not integers.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert!(Fraction::new(4, 2).is_integer());
    /// assert!(!Fraction::new(3, 4).is_integer());
    /// ```
    #[inline]
    pub fn is_integer(&self) -> bool {
        self.denom.is_one()
    }

    /// Sets the fraction to zero by setting the numerator to zero and
    /// the denominator to one.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(5, 7);
    /// f.set_zero();
    /// assert!(f.is_zero());
    /// assert_eq!(f, Fraction::zero());
    /// ```
    #[inline]
    pub fn set_zero(&mut self) {
        self.numer.set_zero();
        self.denom.set_one();
    }

    /// Checks if the fraction represents infinity.
    ///
    /// Returns `true` if the numerator is non-zero and the denominator is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new_raw(1, 0);  // represents infinity
    /// assert!(f.is_infinite());
    ///
    /// let f = Fraction::new_raw(-1, 0); // represents negative infinity
    /// assert!(f.is_infinite());
    ///
    /// let f = Fraction::new(1, 2);
    /// assert!(!f.is_infinite());
    /// ```
    #[inline]
    pub fn is_infinite(&self) -> bool {
        !self.numer.is_zero() && self.denom.is_zero()
    }

    /// Checks if the fraction represents NaN (not a number).
    ///
    /// Returns `true` if both the numerator and denominator are zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new_raw(0, 0);  // represents NaN
    /// assert!(f.is_nan());
    ///
    /// let f = Fraction::new(1, 2);
    /// assert!(!f.is_nan());
    /// ```
    #[inline]
    pub fn is_nan(&self) -> bool {
        self.numer.is_zero() && self.denom.is_zero()
    }

    /// Sets the fraction to NaN (not a number) by setting both the
    /// numerator and denominator to zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(5, 7);
    /// f.set_nan();
    /// assert!(f.is_nan());
    /// ```
    #[inline]
    pub fn set_nan(&mut self) {
        self.numer.set_zero();
        self.denom.set_zero();
    }

    /// Sets the fraction to infinity by setting the numerator to one and
    /// the denominator to zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(5, 7);
    /// f.set_infinite();
    /// assert!(f.is_infinite());
    /// ```
    #[inline]
    pub fn set_infinite(&mut self) {
        self.numer.set_one();
        self.denom.set_zero();
    }
}

impl<T: Clone + Integer> Fraction<T> {
    /// Creates a `Fraction` with a numerator of 1 and a denominator of 1.
    /// This represents the number one as a fraction.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f: Fraction<i32> = Fraction::one();
    /// assert!(f.is_one());
    /// assert_eq!(f, Fraction::new(1, 1));
    /// ```
    #[inline]
    pub fn one() -> Fraction<T> {
        Fraction::new_raw(One::one(), One::one())
    }

    /// Checks if the fraction is equal to one.
    ///
    /// Returns `true` if the numerator equals the denominator and both are non-zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f: Fraction<i32> = Fraction::one();
    /// assert!(f.is_one());
    ///
    /// let f = Fraction::new(2, 2);
    /// assert!(f.is_one());
    ///
    /// let f = Fraction::new(1, 2);
    /// assert!(!f.is_one());
    /// ```
    #[inline]
    pub fn is_one(&self) -> bool {
        self.numer == self.denom && !self.numer.is_zero()
    }

    /// Sets the fraction to one by setting both the numerator and denominator to one.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f: Fraction<i32> = Fraction::new(5, 7);
    /// f.set_one();
    /// assert!(f.is_one());
    /// assert_eq!(f, Fraction::one());
    /// ```
    #[inline]
    pub fn set_one(&mut self) {
        self.numer.set_one();
        self.denom.set_one();
    }
}

impl<T> Fraction<T>
where
    T: Integer + Zero + One + Neg<Output = T> + DivAssign + Copy,
{
    /// The `new` function creates a new `Fraction` object and normalizes it.
    ///
    /// $$ \text{Fraction}(a, b) = \frac{a / \gcd(a,b)}{b / \gcd(a,b)} $$
    ///
    /// Arguments:
    ///
    /// * `num`: The `num` parameter represents the numerator of the fraction. It is the number above
    ///   the fraction line.
    /// * `den`: The parameter `den` represents the denominator of the fraction. It is the number below
    ///   the line in a fraction and represents the total number of equal parts into which the whole is
    ///   divided.
    ///
    /// Returns:
    ///
    /// The `new` function returns a new instance of the `Fraction` struct.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(30, -40);
    /// assert_eq!(f, Fraction::new(-3, 4));
    /// ```
    #[inline]
    pub fn new(num: T, den: T) -> Self {
        let mut res = Fraction {
            numer: num,
            denom: den,
        };
        res.normalize();
        res
    }

    /// The `normalize` function in Rust normalizes a value to a canonical form by ensuring that the
    /// denominator is always non-negative and co-prime with the numerator.
    ///
    /// Returns:
    ///
    /// The `normalize` function returns a value of type `T`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new_raw(30, -40);
    /// let gcd = f.normalize();
    /// assert_eq!(f, Fraction::new(-3, 4));
    /// assert_eq!(gcd, 10);
    /// ```
    #[inline]
    pub fn normalize(&mut self) -> T {
        self.keep_denom_positive();
        self.reduce()
    }

    // #[inline]
    // pub fn abs(self) -> Self {
    //     let mut res = self;
    //     res.numer = const_abs(res.numer);
    //     res
    // }
}

impl<T> Fraction<T>
where
    T: Integer + Zero + One + Neg<Output = T> + Copy + Signed,
{
    /// The `abs` function in Rust returns the absolute of a `Fraction` object.
    ///
    /// $$ \left|\frac{a}{b}\right| = \frac{|a|}{|b|} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(-3, 4);
    /// assert_eq!(f.abs(), Fraction::new(3, 4));
    ///
    /// let f = Fraction::new(3, -4);
    /// assert_eq!(f.abs(), Fraction::new(3, 4));
    /// ```
    #[inline]
    pub fn abs(&self) -> Fraction<T> {
        if self.is_negative() {
            -*self
        } else {
            *self
        }
    }

    /// Returns the sign of the fraction as a new Fraction.
    ///
    /// Returns `1/1` if positive, `0/1` if zero, and `-1/1` if negative.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(3, 4).signum(), Fraction::new(1, 1));
    /// assert_eq!(Fraction::new(-3, 4).signum(), Fraction::new(-1, 1));
    /// assert_eq!(Fraction::new(0, 1).signum(), Fraction::new(0, 1));
    /// ```
    #[inline]
    pub fn signum(&self) -> Fraction<T> {
        if self.is_positive() {
            Self::one()
        } else if self.is_zero() {
            Self::zero()
        } else {
            -Self::one()
        }
    }

    /// Checks if the fraction is strictly positive (numerator > 0).
    #[inline]
    pub fn is_positive(&self) -> bool {
        self.numer.is_positive()
    }

    /// Checks if the fraction is strictly negative (numerator < 0).
    #[inline]
    pub fn is_negative(&self) -> bool {
        self.numer.is_negative()
    }

    /// Returns the multiplicative inverse of this fraction.
    ///
    /// This is the inherent counterpart of the C++ `Fraction::inv()` method and
    /// of the [`Inv`] trait implementation.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(3, 4).inv(), Fraction::new(4, 3));
    /// ```
    #[inline]
    pub fn inv(&self) -> Fraction<T> {
        let mut res = *self;
        res.reciprocal();
        res
    }
}

// String conversions
// macro_rules! impl_formatting {
//     ($fmt_trait:ident, $prefix:expr, $fmt_str:expr, $fmt_alt:expr) => {
//         impl<T: $fmt_trait + Clone + Integer> $fmt_trait for Fraction<T> {
//             #[cfg(feature = "std")]
//             fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
//                 let pre_pad = if self.denom.is_one() {
//                     format!($fmt_str, self.numer)
//                 } else {
//                     if f.alternate() {
//                         format!(concat!($fmt_str, "/", $fmt_alt), self.numer, self.denom)
//                     } else {
//                         format!(concat!($fmt_str, "/", $fmt_str), self.numer, self.denom)
//                     }
//                 };
//                 // TODO: replace with strip_prefix, when stabalized
//                 let (pre_pad, non_negative) = {
//                     if pre_pad.starts_with("-") {
//                         (&pre_pad[1..], false)
//                     } else {
//                         (&pre_pad[..], true)
//                     }
//                 };
//                 f.pad_integral(non_negative, $prefix, pre_pad)
//             }
//             #[cfg(not(feature = "std"))]
//             fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
//                 let plus = if f.sign_plus() && self.numer >= T::zero() {
//                     "+"
//                 } else {
//                     ""
//                 };
//                 if self.denom.is_one() {
//                     if f.alternate() {
//                         write!(f, concat!("{}", $fmt_alt), plus, self.numer)
//                     } else {
//                         write!(f, concat!("{}", $fmt_str), plus, self.numer)
//                     }
//                 } else {
//                     if f.alternate() {
//                         write!(
//                             f,
//                             concat!("{}", $fmt_alt, "/", $fmt_alt),
//                             plus, self.numer, self.denom
//                         )
//                     } else {
//                         write!(
//                             f,
//                             concat!("{}", $fmt_str, "/", $fmt_str),
//                             plus, self.numer, self.denom
//                         )
//                     }
//                 }
//             }
//         }
//     };
// }

// impl_formatting!(Display, "", "{}", "{:#}");
// impl_formatting!(Octal, "0o", "{:o}", "{:#o}");
// impl_formatting!(Binary, "0b", "{:b}", "{:#b}");
// impl_formatting!(LowerHex, "0x", "{:x}", "{:#x}");
// impl_formatting!(UpperHex, "0x", "{:X}", "{:#X}");
// impl_formatting!(LowerExp, "", "{:e}", "{:#e}");
// impl_formatting!(UpperExp, "", "{:E}", "{:#E}");

impl<T: Integer + Zero + One + DivAssign + Copy> Fraction<T> {
    /// The `reduce` function normalizes a fraction to its canonical form by dividing both the
    /// numerator and denominator by their greatest common divisor.
    ///
    /// $$ \frac{a}{b} \to \frac{a / \gcd(a,b)}{b / \gcd(a,b)} $$
    ///
    /// Returns:
    ///
    /// The function `reduce` returns a value of type `T`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new_raw(6, 8);
    /// let gcd = f.reduce();
    ///
    /// assert_eq!(f, Fraction::new(3, 4));
    /// assert_eq!(gcd, 2);
    /// ```
    #[inline]
    pub fn reduce(&mut self) -> T {
        let common = gcd(self.numer, self.denom);
        if common != One::one() && common != Zero::zero() {
            self.numer /= common;
            self.denom /= common;
        }
        common
    }
}

impl<T: Integer + Zero + Neg<Output = T> + Ord + Copy> Fraction<T> {
    /// The `keep_denom_positive` function in Rust normalizes a fraction to a canonical form by ensuring that the
    /// denominator is always non-negative.
    ///
    /// $$ \frac{a}{-b} \to \frac{-a}{b} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new_raw(3, -4);
    /// f.keep_denom_positive();
    ///
    /// assert_eq!(f, Fraction::new(-3, 4)); // numerator becomes -3, denominator becomes positive
    /// ```
    #[inline]
    pub fn keep_denom_positive(&mut self) {
        if self.denom < Zero::zero() {
            self.numer = -self.numer;
            self.denom = -self.denom;
        }
    }

    /// The `reciprocal` function swaps the numerator and denominator of a fraction and normalizes it.
    ///
    /// $$ \left(\frac{a}{b}\right)^{-1} = \frac{b}{a} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(3, 4);
    /// f.reciprocal();
    ///
    /// assert_eq!(f, Fraction::new(4, 3));
    /// ```
    #[inline]
    pub fn reciprocal(&mut self) {
        mem::swap(&mut self.numer, &mut self.denom);
        self.keep_denom_positive();
    }
}

impl<T: Integer + One> From<T> for Fraction<T> {
    /// The `from` function in Rust creates a `Fraction` struct from an integer.
    ///
    /// Arguments:
    ///
    /// * `num`: The `num` parameter is an integer value that will be used to create a new `Fraction` object.
    ///
    /// Returns:
    ///
    /// The `from` function returns a `Fraction` struct.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::<i32>::from(3);
    /// assert_eq!(f, Fraction::<i32>::new(3, 1));
    /// ```
    #[inline]
    fn from(num: T) -> Self {
        Fraction {
            numer: num,
            denom: One::one(),
        }
    }
}

impl From<i32> for Fraction<i64> {
    /// The `from` function in Rust creates a `Fraction` struct from an integer.
    ///
    /// Arguments:
    ///
    /// * `val`: The `val` parameter is an integer value that will be used to create a new `Fraction` object.
    ///
    /// Returns:
    ///
    /// The `from` function returns a `Fraction` struct.
    ///
    /// # Examples
    ///
    /// Basic usage:
    /// ```
    /// use fractions::Fraction;
    ///
    /// let whole = Fraction::<i32>::from(5);
    /// assert_eq!(whole, Fraction::new(5, 1));
    /// ```
    ///
    /// Practical use case - combining with fractions:
    /// ```
    /// use fractions::Fraction;
    ///
    /// let whole = Fraction::<i32>::from(2);
    /// let frac = Fraction::new(1, 3);
    /// let result = whole + frac;
    /// assert_eq!(result, Fraction::new(7, 3));
    /// ```
    #[inline]
    fn from(val: i32) -> Self {
        Fraction {
            numer: val as i64,
            denom: One::one(),
        }
    }
}

impl From<u8> for Fraction<i32> {
    #[inline]
    fn from(val: u8) -> Self {
        Fraction {
            numer: val as i32,
            denom: One::one(),
        }
    }
}

impl From<i8> for Fraction<i32> {
    #[inline]
    fn from(val: i8) -> Self {
        Fraction {
            numer: val as i32,
            denom: One::one(),
        }
    }
}

impl TryFrom<Fraction<i64>> for Fraction<i32> {
    type Error = &'static str;

    fn try_from(val: Fraction<i64>) -> Result<Self, Self::Error> {
        let numer = i32::try_from(*val.numer()).map_err(|_| "numerator overflow")?;
        let denom = i32::try_from(*val.denom()).map_err(|_| "denominator overflow")?;
        Ok(Fraction { numer, denom })
    }
}

impl TryFrom<Fraction<i128>> for Fraction<i64> {
    type Error = &'static str;

    fn try_from(val: Fraction<i128>) -> Result<Self, Self::Error> {
        let numer = i64::try_from(*val.numer()).map_err(|_| "numerator overflow")?;
        let denom = i64::try_from(*val.denom()).map_err(|_| "denominator overflow")?;
        Ok(Fraction { numer, denom })
    }
}

impl<T: Integer + Display> Display for Fraction<T> {
    /// Formats the fraction.
    ///
    /// The default `{}` form mirrors Python's `Fraction` string form: an
    /// integer when the denominator is one, otherwise `numerator/denominator`.
    /// Special values are rendered as `inf`, `-inf` and `nan`.
    ///
    /// The alternate `{:#}` form mirrors the C++ stream operators and always
    /// renders `(numerator/denominator)`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(format!("{}", Fraction::new(3, 4)), "3/4");
    /// assert_eq!(format!("{}", Fraction::new(4, 2)), "2");
    /// assert_eq!(format!("{:#}", Fraction::new(3, 4)), "(3/4)");
    /// assert_eq!(format!("{}", Fraction::new(1, 0)), "inf");
    /// assert_eq!(format!("{}", Fraction::new(0, 0)), "nan");
    /// ```
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if f.alternate() {
            return write!(f, "({}/{})", self.numer, self.denom);
        }
        if self.denom.is_zero() {
            if self.numer.is_zero() {
                return f.write_str("nan");
            }
            return if self.numer < T::zero() {
                f.write_str("-inf")
            } else {
                f.write_str("inf")
            };
        }
        if self.denom.is_one() {
            write!(f, "{}", self.numer)
        } else {
            write!(f, "{}/{}", self.numer, self.denom)
        }
    }
}

/// Error returned when parsing a [`Fraction`] from a string fails.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ParseFractionError {
    /// A short description of the failure.
    pub message: &'static str,
}

impl ParseFractionError {
    const fn new(message: &'static str) -> Self {
        Self { message }
    }
}

impl Display for ParseFractionError {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(self.message)
    }
}

#[cfg(feature = "std")]
impl std::error::Error for ParseFractionError {}

impl<T> FromStr for Fraction<T>
where
    T: Integer + Zero + One + Neg<Output = T> + DivAssign + Copy + FromStr,
{
    type Err = ParseFractionError;

    /// Parses a fraction from a string.
    ///
    /// Accepted forms are `"n/d"`, an integer such as `"5"`, and the special
    /// values `"inf"`, `"-inf"` and `"nan"` (case-insensitive). Decimal input
    /// is not supported.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    /// use core::str::FromStr;
    ///
    /// assert_eq!(Fraction::<i32>::from_str("3/4").unwrap(), Fraction::new(3, 4));
    /// assert_eq!(Fraction::<i32>::from_str("5").unwrap(), Fraction::new(5, 1));
    /// assert!(Fraction::<i32>::from_str("inf").unwrap().is_infinite());
    /// ```
    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let s = s.trim();
        if s.eq_ignore_ascii_case("inf")
            || s.eq_ignore_ascii_case("+inf")
            || s.eq_ignore_ascii_case("infinity")
            || s.eq_ignore_ascii_case("+infinity")
        {
            return Ok(Fraction::new_raw(T::one(), T::zero()));
        }
        if s.eq_ignore_ascii_case("-inf") || s.eq_ignore_ascii_case("-infinity") {
            return Ok(Fraction::new_raw(-T::one(), T::zero()));
        }
        if s.eq_ignore_ascii_case("nan") {
            return Ok(Fraction::new_raw(T::zero(), T::zero()));
        }
        if let Some((num_str, den_str)) = s.split_once('/') {
            let num = num_str
                .trim()
                .parse::<T>()
                .map_err(|_| ParseFractionError::new("invalid numerator"))?;
            let den = den_str
                .trim()
                .parse::<T>()
                .map_err(|_| ParseFractionError::new("invalid denominator"))?;
            return Ok(Fraction::new(num, den));
        }
        let num = s
            .parse::<T>()
            .map_err(|_| ParseFractionError::new("invalid integer"))?;
        Ok(Fraction::from_raw(num, T::one()))
    }
}

impl<T: Integer + One + Zero> Default for Fraction<T> {
    /// The `default` function returns a default `Fraction` object with numerator 0 and denominator 1.
    ///
    /// Returns:
    ///
    /// The `default()` function is returning a `Fraction` object with the numerator set to zero and the
    /// denominator set to one.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::<i32>::default();
    /// assert_eq!(f, Fraction::zero());
    /// ```
    #[inline]
    fn default() -> Self {
        Fraction {
            numer: Zero::zero(),
            denom: One::one(),
        }
    }
}

// From integer
// impl<T> From<T> for Fraction<T>
// where
//     T: Clone + Integer,
// {
//     fn from(x: T) -> Fraction<T> {
//         Fraction::new_raw(x, One::one())
//     }
// }

impl<T: Integer + Copy> Fraction<T> {
    /// The `cross` function calculates the cross product of two values.
    ///
    /// $$ \frac{a}{b} \times \frac{c}{d} = ad - bc $$
    ///
    /// Arguments:
    ///
    /// * `rhs`: The parameter `rhs` is a reference to another object of the same type as `self`.
    ///
    /// Returns:
    ///
    /// The cross product of two values of type T.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f1 = Fraction::new(3, 4);
    /// let f2 = Fraction::new(-5, 6);
    /// let res = f1.cross(&f2);
    /// assert_eq!(res, 38);
    /// ```
    #[inline]
    pub fn cross(&self, rhs: &Self) -> T {
        self.numer * rhs.denom - self.denom * rhs.numer
    }
}

impl<T> Fraction<T>
where
    T: Integer + Zero + One + Neg<Output = T> + DivAssign + Copy,
{
    /// Increments the fraction by one in place.
    ///
    /// Rust has no overloadable `++` operator, so this method provides the
    /// functionality of the C++ `operator++`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 2);
    /// f.increment();
    /// assert_eq!(f, Fraction::new(3, 2));
    /// ```
    #[inline]
    pub fn increment(&mut self) {
        self.numer = self.numer + self.denom;
    }

    /// Decrements the fraction by one in place.
    ///
    /// Rust has no overloadable `--` operator, so this method provides the
    /// functionality of the C++ `operator--`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(3, 2);
    /// f.decrement();
    /// assert_eq!(f, Fraction::new(1, 2));
    /// ```
    #[inline]
    pub fn decrement(&mut self) {
        self.numer = self.numer - self.denom;
    }

    /// Converts the fraction to an integer, truncating toward zero.
    ///
    /// Mirrors Python's `Fraction.__int__` / C++ `to_int()`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(7, 3).to_int(), 2);
    /// assert_eq!(Fraction::new(-7, 3).to_int(), -2);
    /// ```
    #[inline]
    pub fn to_int(&self) -> T {
        self.numer / self.denom
    }

    /// Returns the integer part, truncating toward zero.
    ///
    /// This mirrors the C++ `floor()` implementation, which performs integer
    /// division (truncation toward zero), not mathematical flooring.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(7, 3).floor(), 2);
    /// assert_eq!(Fraction::new(-7, 3).floor(), -2);
    /// ```
    #[inline]
    pub fn floor(&self) -> T {
        self.numer / self.denom
    }

    /// Returns the ceiling of the fraction.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(7, 3).ceil(), 3);
    /// assert_eq!(Fraction::new(-7, 3).ceil(), -2);
    /// ```
    #[inline]
    pub fn ceil(&self) -> T {
        if self.numer >= T::zero() {
            (self.numer + self.denom - T::one()) / self.denom
        } else {
            self.numer / self.denom
        }
    }

    /// Rounds to the nearest integer (ties to even).
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(5, 2).round(), 2);
    /// assert_eq!(Fraction::new(7, 2).round(), 4);
    /// ```
    #[inline]
    pub fn round(&self) -> T {
        let floor_val = self.floor();
        let remainder = self.numer % self.denom;
        let two = T::one() + T::one();
        if remainder * two < self.denom {
            floor_val
        } else if remainder * two > self.denom {
            floor_val + T::one()
        } else if floor_val % two == T::zero() {
            floor_val
        } else {
            floor_val + T::one()
        }
    }

    /// Rounds to `ndigits` decimal places.
    ///
    /// This mirrors the C++ `round(int ndigits)` implementation, which first
    /// rounds to an integer and then rescales it by a power of ten (so the
    /// result is always an integer-valued fraction).
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(35, 10).round_to(1), Fraction::new(4, 1));
    /// assert_eq!(Fraction::new(3567, 1000).round_to(2), Fraction::new(4, 1));
    /// ```
    #[inline]
    pub fn round_to(&self, ndigits: i32) -> Fraction<T> {
        let ten = T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one()
            + T::one();
        let mut shift = T::one();
        let mut remaining = ndigits.unsigned_abs();
        while remaining > 0 {
            shift = shift * ten;
            remaining -= 1;
        }
        Fraction::new(self.round() * shift, shift)
    }

    /// Truncates toward zero, returning an integer-valued fraction.
    #[inline]
    pub fn trunc(&self) -> Fraction<T> {
        Fraction::from_raw(self.to_int(), T::one())
    }

    /// Returns the fractional part, with division rounded toward zero.
    ///
    /// Satisfies `self == self.trunc() + self.fract()`.
    #[inline]
    pub fn fract(&self) -> Fraction<T> {
        Fraction::from_raw(self.numer % self.denom, self.denom)
    }

    /// Raises the fraction to an integer power.
    ///
    /// Handles negative exponents by inverting the fraction first. Special
    /// values follow the crate's convention: `nan` propagates, `inf^0 = 1`,
    /// `inf^positive = inf`, `inf^negative = 0`, and `0^negative = inf`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(Fraction::new(2, 3).pow(2), Fraction::new(4, 9));
    /// assert_eq!(Fraction::new(2, 3).pow(-2), Fraction::new(9, 4));
    /// assert_eq!(Fraction::new(2, 3).pow(0), Fraction::new(1, 1));
    /// ```
    pub fn pow(&self, exponent: i32) -> Fraction<T> {
        if self.is_nan() {
            return Fraction::new_raw(T::zero(), T::zero());
        }
        if exponent == 0 {
            return Fraction::one();
        }
        if self.is_infinite() {
            return if exponent > 0 {
                *self
            } else {
                Fraction::zero()
            };
        }

        let (numer, denom) = if exponent < 0 {
            if self.is_zero() {
                return Fraction::new_raw(T::one(), T::zero());
            }
            (self.denom, self.numer)
        } else {
            (self.numer, self.denom)
        };

        let mut exp = exponent.unsigned_abs();
        let mut base_numer = numer;
        let mut base_denom = denom;
        let mut result_numer = T::one();
        let mut result_denom = T::one();
        while exp > 0 {
            if exp & 1 == 1 {
                result_numer = result_numer * base_numer;
                result_denom = result_denom * base_denom;
            }
            exp >>= 1;
            if exp > 0 {
                base_numer = base_numer * base_numer;
                base_denom = base_denom * base_denom;
            }
        }
        Fraction::new(result_numer, result_denom)
    }

    /// Returns `floor(self / other)` as an integer.
    ///
    /// # Panics
    ///
    /// Panics if `other` is zero.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let a = Fraction::new(7, 3);
    /// let b = Fraction::new(2, 3);
    /// assert_eq!(a.floor_div(&b), 3);
    ///
    /// let c = Fraction::new(-7, 3);
    /// assert_eq!(c.floor_div(&b), -4);
    /// ```
    #[inline]
    pub fn floor_div(&self, other: &Self) -> T {
        assert!(!other.numer.is_zero(), "Division by zero in floor_div");
        let numerator_product = self.numer * other.denom;
        let denominator_product = self.denom * other.numer;
        if (numerator_product >= T::zero()) == (denominator_product > T::zero()) {
            return numerator_product / denominator_product;
        }
        let quotient = numerator_product / denominator_product;
        if numerator_product % denominator_product != T::zero() {
            quotient - T::one()
        } else {
            quotient
        }
    }
}

impl<T: Integer + ToPrimitive> Fraction<T> {
    /// Converts the fraction to an `f64`.
    ///
    /// Mirrors C++ `to_double()`. Infinity and NaN are produced naturally when
    /// the denominator is zero.
    #[inline]
    pub fn to_double(&self) -> f64 {
        self.numer.to_f64().unwrap_or(f64::NAN) / self.denom.to_f64().unwrap_or(f64::NAN)
    }

    /// Converts the fraction to an `f32`.
    ///
    /// Mirrors C++ `to_float()`.
    #[inline]
    pub fn to_float(&self) -> f32 {
        self.numer.to_f32().unwrap_or(f32::NAN) / self.denom.to_f32().unwrap_or(f32::NAN)
    }
}

// impl<T: Integer + Neg<Output = T>> Neg for Fraction<T> {
//     type Output = Fraction<T>;

//     /// The `neg` function in Rust returns the negation of a `Fraction` object.
//     ///
//     /// Examples:
//     ///
//     /// ```rust
//     /// use fractions::Fraction;
//     /// let mut f = Fraction::new(3, 4);
//     ///
//     /// assert_eq!(-f, Fraction::new(-3, 4));
//     /// ```
//     #[inline]
//     fn neg(self) -> Self::Output {
//         let mut res = self;
//         res.numer = -res.numer;
//         res
//     }
// }

impl<T> Neg for Fraction<T>
where
    T: Integer + Neg<Output = T>,
{
    type Output = Fraction<T>;

    /// The `neg` function in Rust returns the negation of a `Fraction` object.
    ///
    /// $$ -\frac{a}{b} = \frac{-a}{b} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    /// use core::ops::Neg;
    ///
    /// let f = Fraction::new(3, 4);
    /// assert_eq!(f.neg(), Fraction::new(-3, 4));
    /// assert_eq!(-f, Fraction::new(-3, 4));
    /// ```
    #[inline]
    fn neg(self) -> Fraction<T> {
        Fraction::new_raw(-self.numer, self.denom)
    }
}

impl<T> Neg for &Fraction<T>
where
    T: Clone + Integer + Neg<Output = T>,
{
    type Output = Fraction<T>;

    /// Negates the given immutable fraction reference by cloning and negating
    /// the clone.
    ///
    /// $$ -\frac{a}{b} = \frac{-a}{b} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(3, 4);
    /// let g = -&f;
    /// assert_eq!(g, Fraction::new(-3, 4));
    /// ```
    #[inline]
    fn neg(self) -> Fraction<T> {
        -self.clone()
    }
}

impl<T> Inv for Fraction<T>
where
    T: Clone + Integer + Neg<Output = T> + Copy,
{
    type Output = Fraction<T>;

    /// The `inv` function inverts the `Fraction` object in place.
    ///
    /// It clones the fraction, calls `reciprocal` on the clone to invert it,
    /// and returns the inverted fraction, leaving the original unchanged.
    ///
    /// $$ \left(\frac{a}{b}\right)^{-1} = \frac{b}{a} $$
    ///
    /// # Examples
    ///
    /// ```
    /// use num_traits::ops::inv::Inv;
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(-3, 4);
    /// let inv_f = f.inv();
    /// assert_eq!(inv_f, Fraction::new(-4, 3));
    /// ```
    #[inline]
    fn inv(self) -> Fraction<T> {
        let mut res = self;
        res.reciprocal();
        res
    }
}

impl<T: Integer + PartialEq + Copy + DivAssign> PartialEq<T> for Fraction<T> {
    /// The above code is defining a Rust documentation comment for a function called `Equal to`. It
    /// provides examples of how to use the function to check if a `Fraction` object is equal to a given
    /// value. The examples demonstrate creating `Fraction` objects and using the `==` and `!=`
    /// operators to compare them with the given value.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::from(3);
    /// let g = Fraction::new(3, 4);
    ///
    /// assert!(f == 3);
    /// assert!(g != 3);
    /// ```
    #[inline]
    fn eq(&self, other: &T) -> bool {
        self.denom == One::one() && self.numer == *other
    }
}
// impl<T: Num + Eq + Clone> Eq for Fraction<T> {}

impl<T: Integer + PartialOrd + Copy + DivAssign> PartialOrd<T> for Fraction<T> {
    /// The `partial_cmp` function compares a `Fraction` object with another object of type `T` and
    /// returns an `Option<Ordering>` indicating the relationship between the two objects.
    ///
    /// Arguments:
    ///
    /// * `other`: The `other` parameter is a reference to a value of type `T`. It is used to compare
    ///   with the current `Fraction` instance (`self`) to determine the ordering relationship between
    ///   them.
    ///
    /// Returns:
    ///
    /// The `partial_cmp` function returns an `Option<Ordering>`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(3, 4);
    ///
    /// assert!(f < 1);
    /// assert!(f > 0);
    /// ```
    fn partial_cmp(&self, other: &T) -> Option<Ordering> {
        if self.denom == One::one() || *other == Zero::zero() {
            return self.numer.partial_cmp(other);
        }
        let mut lhs = Self {
            numer: self.numer,
            denom: *other,
        };
        let rhs = self.denom;
        lhs.reduce();
        lhs.numer.partial_cmp(&(lhs.denom * rhs))
    }
}

macro_rules! scalar_ord_eq {
    ($($scalar:ident),*) => (
        $(
            impl PartialEq<Fraction<$scalar>> for $scalar {
                /// The function checks if the given fraction is equal to a scalar value.
                ///
                /// Arguments:
                ///
                /// * `other`: A reference to another Fraction object with a scalar type specified by
                ///   the generic parameter .
                ///
                /// Returns:
                ///
                /// A boolean value is being returned.
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(2, 1);
                /// assert!(2 == f);
                /// assert!(f == 2);
                /// ```
                #[inline]
                fn eq(&self, other: &Fraction<$scalar>) -> bool {
                    other.denom == 1 as $scalar && other.numer == *self
                }
            }

            impl PartialOrd<Fraction<$scalar>> for $scalar {
                /// The function compares two fractions and returns an ordering between them.
                ///
                /// Arguments:
                ///
                /// * `other`: `other` is a reference to a `Fraction` object with a generic type
                ///   parameter ``.
                ///
                /// Returns:
                ///
                /// an `Option<Ordering>`.
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(3, 2);
                /// assert!(2 > f);
                /// assert!(f < 2);
                /// ```
                fn partial_cmp(&self, other: &Fraction<$scalar>) -> Option<Ordering> {
                    if other.denom == 1 as $scalar || *self == 0 as $scalar {
                        return self.partial_cmp(&other.numer);
                    }
                    let mut rhs = Fraction {
                        numer: other.numer.clone(),
                        denom: self.clone(),
                    };
                    let lhs = other.denom.clone();
                    rhs.normalize();
                    (lhs * rhs.denom).partial_cmp(&rhs.numer)
                }
            }
        )*
    );
}

scalar_ord_eq!(i8, i16, i32, i64, i128, isize);

macro_rules! scalar_arithmetic {
    ($($scalar:ident),*) => (
        $(
            impl Add<Fraction<$scalar>> for $scalar {
                type Output = Fraction<$scalar>;

                /// Adds a fraction to an integer (integer on the left).
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(1, 2);
                /// assert_eq!(1 + f, Fraction::new(3, 2));
                /// ```
                #[inline]
                fn add(self, rhs: Fraction<$scalar>) -> Self::Output {
                    Fraction::from(self) + rhs
                }
            }

            impl Sub<Fraction<$scalar>> for $scalar {
                type Output = Fraction<$scalar>;

                /// Subtracts a fraction from an integer (integer on the left).
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(1, 2);
                /// assert_eq!(1 - f, Fraction::new(1, 2));
                /// ```
                #[inline]
                fn sub(self, rhs: Fraction<$scalar>) -> Self::Output {
                    Fraction::from(self) - rhs
                }
            }

            impl Mul<Fraction<$scalar>> for $scalar {
                type Output = Fraction<$scalar>;

                /// Multiplies an integer by a fraction (integer on the left).
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(1, 2);
                /// assert_eq!(2 * f, Fraction::new(1, 1));
                /// ```
                #[inline]
                fn mul(self, rhs: Fraction<$scalar>) -> Self::Output {
                    Fraction::from(self) * rhs
                }
            }

            impl Div<Fraction<$scalar>> for $scalar {
                type Output = Fraction<$scalar>;

                /// Divides an integer by a fraction (integer on the left).
                ///
                /// # Examples
                ///
                /// ```
                /// use fractions::Fraction;
                ///
                /// let f = Fraction::new(1, 2);
                /// assert_eq!(1 / f, Fraction::new(2, 1));
                /// ```
                #[inline]
                fn div(self, rhs: Fraction<$scalar>) -> Self::Output {
                    Fraction::from(self) / rhs
                }
            }
        )*
    );
}

scalar_arithmetic!(i8, i16, i32, i64, i128, isize);

impl<T: Integer + PartialOrd + Copy + DivAssign> PartialOrd for Fraction<T> {
    /// Compares two fractions for ordering.
    ///
    /// Returns `Some(Ordering)` indicating the relationship between the two fractions.
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Integer + Ord + Copy + DivAssign> Ord for Fraction<T> {
    /// Compares two fractions and returns their ordering.
    ///
    /// $$ \frac{a}{b} < \frac{c}{d} \iff a d < c b $$
    ///
    /// This implementation compares fractions by cross-multiplying to avoid
    /// precision loss.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let f = Fraction::new(3, 4);
    /// let g = Fraction::new(5, 7);
    ///
    /// assert!(f > g);
    /// ```
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        if self.denom == other.denom {
            return self.numer.cmp(&other.numer);
        }
        let mut lhs = Self {
            numer: self.numer,
            denom: other.numer,
        };
        let mut rhs = Self {
            numer: self.denom,
            denom: other.denom,
        };
        lhs.reduce();
        rhs.reduce();
        (lhs.numer * rhs.denom).cmp(&(lhs.denom * rhs.numer))
    }
}

// Op Assign

impl<T> MulAssign for Fraction<T>
where
    T: Integer + Copy + NumAssign + Signed + Neg<Output = T> + Zero + One,
{
    /// The function performs a multiplication assignment operation on two objects of the same type.
    ///
    /// $$ \frac{a}{b} \cdot \frac{c}{d} = \frac{ac}{bd} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a reference to another instance of the same type as `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 2);
    /// f *= Fraction::new(2, 3);
    ///
    /// assert_eq!(f, Fraction::new(1, 3));
    /// ```
    fn mul_assign(&mut self, other: Self) {
        if self.is_nan() || other.is_nan() {
            self.set_nan();
            return;
        }
        if (self.is_infinite() && other.is_zero()) || (self.is_zero() && other.is_infinite()) {
            self.set_nan();
            return;
        }
        if self.is_zero() || other.is_zero() {
            self.set_zero();
            return;
        }
        if self.is_infinite() || other.is_infinite() {
            if self.is_negative() ^ other.is_negative() {
                self.numer = -T::one();
            } else {
                self.numer = T::one();
            }
            self.denom = T::zero();
            return;
        }

        let mut rhs = other;
        mem::swap(&mut self.numer, &mut rhs.numer);
        self.reduce();
        rhs.reduce();
        self.numer *= rhs.numer;
        self.denom *= rhs.denom;
    }
}

// impl<T> Mul for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn mul(self, other: Self) -> Self::Output {
//         let mut res = self;
//         res.mul_assign(other);
//         res
//     }
// }

impl<T> DivAssign for Fraction<T>
where
    T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One + Signed,
{
    /// The function performs division assignment on a mutable reference to a struct, swapping and
    /// multiplying its numerator and denominator with another struct.
    ///
    /// $$ \frac{a}{b} \div \frac{c}{d} = \frac{ad}{bc} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a reference to another instance of the same type as `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 2);
    /// f /= Fraction::new(2, 3);
    ///
    /// assert_eq!(f, Fraction::new(3, 4));
    /// ```
    fn div_assign(&mut self, other: Self) {
        if self.is_nan() || other.is_nan() {
            self.set_nan();
            return;
        }
        if self.is_infinite() && other.is_infinite() {
            self.set_nan();
            return;
        }
        if self.is_zero() && other.is_zero() {
            self.set_nan();
            return;
        }
        if other.is_zero() {
            if self.is_negative() {
                self.numer = -T::one();
            } else {
                self.numer = T::one();
            }
            self.denom = T::zero();
            return;
        }
        if self.is_infinite() {
            return;
        }
        if other.is_infinite() {
            self.set_zero();
            return;
        }

        let mut rhs = other;
        mem::swap(&mut self.denom, &mut rhs.numer);
        self.normalize();
        rhs.reduce();
        self.numer *= rhs.denom;
        self.denom *= rhs.numer;
    }
}

impl<T> RemAssign for Fraction<T>
where
    T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One,
{
    /// Computes the remainder in place, following the C++ `operator%=`
    /// convention `(a/b) % (c/d) = ((a*d) % (c*b)) / (b*d)`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(7, 3);
    /// f %= Fraction::new(2, 3);
    /// assert_eq!(f, Fraction::new(1, 3));
    /// ```
    fn rem_assign(&mut self, other: Self) {
        *self = *self % other;
    }
}

impl<T> Rem for Fraction<T>
where
    T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One,
{
    type Output = Self;

    /// Computes the remainder of dividing two fractions.
    ///
    /// `(a/b) % (c/d) = ((a*d) % (c*b)) / (b*d)`.
    ///
    /// As in the rest of the crate, a zero divisor or a NaN operand yields NaN.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// assert_eq!(
    ///     Fraction::new(7, 3) % Fraction::new(2, 3),
    ///     Fraction::new(1, 3)
    /// );
    /// ```
    fn rem(self, other: Self) -> Self::Output {
        if self.is_nan() || other.is_nan() || other.is_zero() {
            return Fraction::new_raw(T::zero(), T::zero());
        }
        if self.is_infinite() || other.is_infinite() {
            return Fraction::new_raw(T::zero(), T::zero());
        }
        let numerator = self.numer * other.denom;
        let denominator = other.numer * self.denom;
        let remainder = numerator % denominator;
        Fraction::new(remainder, self.denom * other.denom)
    }
}

// impl<T> Div for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One,
// {
//     type Output = Self;
//
//     fn div(self, other: Self) -> Self::Output {
//         let mut res = self;
//         res /= other;
//         res
//     }
// }

impl<T> SubAssign for Fraction<T>
where
    T: Integer + Copy + NumAssign + Neg<Output = T>,
{
    /// The function `sub_assign` subtracts another value from the current value and normalizes the
    /// result.
    ///
    /// $$ \frac{a}{b} - \frac{c}{d} = \frac{ad - bc}{bd} $$
    ///
    /// Arguments:
    ///
    /// * `other`: The `other` parameter is of the same type as `self` and represents another instance
    ///   of the same struct or class.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(3, 4);
    /// f -= Fraction::new(1, 4);
    ///
    /// assert_eq!(f, Fraction::new(1, 2));
    /// ```
    fn sub_assign(&mut self, other: Self) {
        if self.is_nan() || other.is_nan() {
            self.set_nan();
            return;
        }
        if self.is_infinite() && other.is_infinite() {
            self.set_nan();
            return;
        }
        if self.is_infinite() {
            return;
        }
        if other.is_infinite() {
            *self = -other;
            return;
        }

        if self.denom == other.denom {
            self.numer -= other.numer;
            self.reduce();
            return;
        }

        let common = gcd(self.denom, other.denom);
        if common == One::one() {
            self.numer = self.numer * other.denom - self.denom * other.numer;
            self.denom *= other.denom;
            self.keep_denom_positive();
            return;
        }
        let left = self.denom / common;
        let right = other.denom / common;
        self.numer = right * self.numer - left * other.numer;
        self.denom *= right;
        self.normalize();
    }
}

// impl<T> Sub for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn sub(self, other: Self) -> Self::Output {
//         let mut res = self;
//         res -= other;
//         res
//     }
// }

impl<T> AddAssign for Fraction<T>
where
    T: Integer + Copy + NumAssign + Zero + One + Signed,
{
    /// The function `add_assign` adds two fractions together and assigns the result to the first
    /// fraction.
    ///
    /// $$ \frac{a}{b} + \frac{c}{d} = \frac{ad + bc}{bd} $$
    ///
    /// Arguments:
    ///
    /// * `other`: The `other` parameter is of type `Self`, which means it is the same type as the
    ///   struct or object that the `add_assign` method belongs to.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 4);
    /// f += Fraction::new(1, 4);
    ///
    /// assert_eq!(f, Fraction::new(1, 2));
    /// ```
    fn add_assign(&mut self, other: Self) {
        if self.is_nan() || other.is_nan() {
            self.set_nan();
            return;
        }
        if self.is_infinite() && other.is_infinite() {
            if self.is_negative() ^ other.is_negative() {
                self.set_nan();
            }
            return;
        }
        if self.is_infinite() {
            return;
        }
        if other.is_infinite() {
            *self = other;
            return;
        }

        if self.denom == other.denom {
            self.numer += other.numer;
            self.reduce();
            return;
        }

        let common = gcd(self.denom, other.denom);
        if common == One::one() {
            self.numer = self.numer * other.denom + self.denom * other.numer;
            self.denom *= other.denom;
            self.keep_denom_positive();
            return;
        }
        let left = self.denom / common;
        let right = other.denom / common;
        self.numer = right * self.numer + left * other.numer;
        self.denom *= right;
        self.normalize();
    }
}

// impl<T> Add for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn add(self, other: Self) -> Self::Output {
//         let mut res = self;
//         res += other;
//         res
//     }
// }

impl<T> MulAssign<T> for Fraction<T>
where
    T: Integer + Copy + NumAssign,
{
    /// The function performs a multiplication assignment operation on a mutable reference to a value.
    ///
    /// $$ \frac{a}{b} \cdot s = \frac{a \cdot s}{b} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a generic parameter of type `T`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 2);
    /// f *= 2;
    ///
    /// assert_eq!(f, Fraction::new(1, 1));
    /// ```
    fn mul_assign(&mut self, other: T) {
        let mut rhs = other;
        mem::swap(&mut self.numer, &mut rhs);
        self.reduce();
        self.numer *= rhs;
    }
}

// impl<T> Mul<T> for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn mul(self, other: T) -> Self::Output {
//         let mut res = self;
//         res *= other;
//         res
//     }
// }

impl<T> DivAssign<T> for Fraction<T>
where
    T: Integer + Copy + NumAssign + Neg<Output = T>,
{
    /// The function performs division assignment by swapping the denominator with the given value,
    /// normalizing the fraction, and multiplying the denominator by the swapped value.
    ///
    /// $$ \frac{a}{b} \div s = \frac{a}{b \cdot s} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a generic parameter of type `T`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 2);
    /// f /= 2;
    ///
    /// assert_eq!(f, Fraction::new(1, 4));
    /// ```
    #[allow(clippy::suspicious_op_assign_impl)]
    fn div_assign(&mut self, other: T) {
        let mut rhs = other;
        mem::swap(&mut self.denom, &mut rhs);
        self.normalize();
        self.denom *= rhs;
    }
}

// impl<T> Div<T> for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One,
// {
//     type Output = Self;
//
//     fn div(self, other: T) -> Self::Output {
//         let mut res = self;
//         res /= other;
//         res
//     }
// }

impl<T> SubAssign<T> for Fraction<T>
where
    T: Integer + Copy + NumAssign,
{
    /// The function subtracts a value from a numerator and updates the fraction.
    ///
    /// $$ \frac{a}{b} - s = \frac{a - b \cdot s}{b} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a generic parameter `T` which represents the value being subtracted from
    ///   `self.numer`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(3, 4);
    /// f -= 1;
    ///
    /// assert_eq!(f, Fraction::new(-1, 4));
    /// ```
    fn sub_assign(&mut self, other: T) {
        if self.denom == One::one() {
            self.numer -= other;
            self.reduce();
            return;
        }

        let mut rhs = other;
        mem::swap(&mut self.denom, &mut rhs);
        let common_n = self.reduce();
        mem::swap(&mut self.denom, &mut rhs);
        self.numer -= self.denom * rhs;
        self.reduce();
        self.numer *= common_n;
    }
}

// impl<T> Sub<T> for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn sub(self, other: T) -> Self::Output {
//         let mut res = self;
//         res -= other;
//         res
//     }
// }

impl<T> AddAssign<T> for Fraction<T>
where
    T: Integer + Copy + NumAssign + Zero + One,
{
    /// The function `add_assign` adds a value to a numerator and updates the fraction.
    ///
    /// $$ \frac{a}{b} + s = \frac{a + b \cdot s}{b} $$
    ///
    /// Arguments:
    ///
    /// * `other`: `other` is a generic parameter `T` which represents the value being added to `self`.
    ///
    /// # Examples
    ///
    /// ```
    /// use fractions::Fraction;
    ///
    /// let mut f = Fraction::new(1, 4);
    /// f += 1;
    ///
    /// assert_eq!(f, Fraction::new(5, 4));
    /// ```
    fn add_assign(&mut self, other: T) {
        if self.denom == One::one() {
            self.numer += other;
            self.reduce();
            return;
        }

        let mut rhs = other;
        mem::swap(&mut self.denom, &mut rhs);
        let common_n = self.reduce();
        mem::swap(&mut self.denom, &mut rhs);
        self.numer += self.denom * rhs;
        self.reduce();
        self.numer *= common_n;
    }
}

// impl<T> Add<T> for Fraction<T>
// where
//     T: Integer + Copy + NumAssign + Zero + One,
// {
//     type Output = Self;
//
//     fn add(self, other: T) -> Self::Output {
//         let mut res = self;
//         res += other;
//         res
//     }
// }

macro_rules! forward_op_assign {
    (impl $imp:ident, $method:ident, $($tr:ident),*) => {
        impl<'a, T> $imp<&'a Fraction<T>> for Fraction<T>
        where
            T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One $(+ $tr)*,
        {
            #[inline]
            fn $method(&mut self, other: &Self) {
                self.$method(other.clone())
            }
        }

        impl<'a, T> $imp<&'a T> for Fraction<T>
        where
            T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One $(+ $tr)*,
        {
            #[inline]
            fn $method(&mut self, other: &T) {
                self.$method(other.clone())
            }
        }
    };
}

forward_op_assign!(impl AddAssign, add_assign, Signed);
forward_op_assign!(impl SubAssign, sub_assign,);
forward_op_assign!(impl MulAssign, mul_assign, Signed);
forward_op_assign!(impl DivAssign, div_assign, Signed);

macro_rules! forward_op {
    (impl $imp:ident, $method:ident, $op_assign:ident, $($tr:ident),*) => {
        impl<T> $imp for Fraction<T>
        where
            T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One $(+ $tr)*,
        {
            type Output = Self;

            #[inline]
            fn $method(self, other: Self) -> Self::Output {
                let mut res = self;
                res.$op_assign(other);
                res
            }
        }

        impl<T> $imp<T> for Fraction<T>
        where
            T: Integer + Copy + NumAssign + Neg<Output = T> + Zero + One $(+ $tr)*,
        {
            type Output = Self;

            #[inline]
            fn $method(self, other: T) -> Self::Output {
                let mut res = self;
                res.$op_assign(other);
                res
            }
        }
    };
}

forward_op!(impl Add, add, add_assign, Signed);
forward_op!(impl Sub, sub, sub_assign,);
forward_op!(impl Mul, mul, mul_assign, Signed);
forward_op!(impl Div, div, div_assign, Signed);

// ---------------------------------------------------------------------------
// num_traits::Zero / One implementations for Fraction
// ---------------------------------------------------------------------------

impl<T: Integer + Copy + NumAssign + Signed + Zero + One> Zero for Fraction<T> {
    #[inline]
    fn zero() -> Self {
        Fraction::zero()
    }
    #[inline]
    fn is_zero(&self) -> bool {
        self.is_zero()
    }
}

impl<T: Integer + Copy + NumAssign + Signed + Zero + One> One for Fraction<T> {
    #[inline]
    fn one() -> Self {
        Fraction::one()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn test_neg() {
        let frac = Fraction::new(-3, 4);
        assert_eq!(-frac, frac.abs());
    }

    proptest! {
        #[test]
        fn check_eq(num in any::<u32>(), den in any::<u32>()) {
            let frac = Fraction::new(num as i32, den as i32);
            assert!(frac == frac);
        }

        #[test]
        fn check_neg(num in any::<u32>(), den in any::<u32>()) {
            let frac = Fraction::new(num as i32, den as i32);
            assert!(frac == -(-frac));
        }

        #[test]
        fn check_reciprocal(num in any::<i32>()) {
            let mut frac = Fraction::new(num / 2, 10000);
            let original = frac;
            frac.reciprocal();
            frac.reciprocal();
            assert!(frac == original);
        }

        #[test]
        fn check_default(num in any::<u32>(), den in any::<u32>()) {
            let frac = Fraction::new(num as i32, den as i32);
            let zero = Fraction::<i32>::default();
            assert!(frac == frac + zero);
        }

        #[test]
        fn check_mul(num1 in any::<u16>(), den2 in any::<u16>()) {
            let frac1 = Fraction::new(num1 as i32, 2000000000);
            let frac2 = Fraction::new(2000000000, den2 as i32);
            assert!(frac1 * frac2 == frac2 * frac1);
        }

        #[test]
        fn check_add(den1 in any::<u32>(), den2 in any::<u32>()) {
            let frac1 = Fraction::new(2000000001_i128, den1 as i128);
            let frac2 = Fraction::new(2000000009_i128, den2 as i128);
            assert!(frac1 + frac2 == frac2 + frac1);
        }

        #[test]
        fn check_add_sub(num1 in any::<u32>(), num2 in any::<u32>()) {
            let frac1 = Fraction::new(num1 as i128, 2000000001_i128);
            let frac2 = Fraction::new(num2 as i128, 2000000009_i128);
            assert!(frac1 == (frac1 + frac2) - frac2);
        }
    }

    #[test]
    fn test_const_abs() {
        assert_eq!(const_abs(-10), 10);
        assert_eq!(const_abs(10), 10);
        assert_eq!(const_abs(0), 0);
    }

    #[test]
    fn test_const_gcd() {
        assert_eq!(const_gcd(30, -40), 10);
        assert_eq!(const_gcd(30, 40), 10);
        assert_eq!(const_gcd(0, 5), 5);
        assert_eq!(const_gcd(5, 0), 5);
        assert_eq!(const_gcd(-30, -40), 10);
    }

    #[test]
    fn test_fraction_construction() {
        // Default construction
        let frac: Fraction<i32> = Fraction::default();
        assert_eq!(frac.numer(), &0);
        assert_eq!(frac.denom(), &1);

        // From integer
        // let frac = Fraction::from(5);
        let frac = Fraction::new(5, 1);
        assert_eq!(frac.numer(), &5);
        assert_eq!(frac.denom(), &1);

        // New raw
        let frac_raw = Fraction::new_raw(3, 4);
        assert_eq!(frac_raw.numer(), &3);
        assert_eq!(frac_raw.denom(), &4);

        // New with normalization
        let frac_norm = Fraction::new(2, 4);
        assert_eq!(frac_norm.numer(), &1);
        assert_eq!(frac_norm.denom(), &2);

        // Negative denominator
        let frac_neg = Fraction::new(3, -4);
        assert_eq!(frac_neg.numer(), &-3);
        assert_eq!(frac_neg.denom(), &4);
    }

    #[test]
    fn test_fraction_normalization() {
        let mut frac1 = Fraction::new_raw(4, 6);
        assert_eq!(frac1.reduce(), 2);
        assert_eq!(frac1.numer(), &2);
        assert_eq!(frac1.denom(), &3);

        let mut frac2 = Fraction::new_raw(3, -4);
        frac2.keep_denom_positive();
        assert_eq!(frac2.numer(), &-3);
        assert_eq!(frac2.denom(), &4);

        let mut frac3 = Fraction::new_raw(10, -5);
        frac3.normalize();
        assert_eq!(frac3.numer(), &-2);
        assert_eq!(frac3.denom(), &1);
    }

    #[test]
    fn test_fraction_arithmetic() {
        let f1 = Fraction::new(1, 2);
        let f2 = Fraction::new(1, 3);

        // Addition
        assert_eq!(f1 + f2, Fraction::new(5, 6));
        assert_eq!(f1 + 1, Fraction::new(3, 2));

        // Subtraction
        assert_eq!(f1 - f2, Fraction::new(1, 6));
        assert_eq!(f1 - 1, Fraction::new(-1, 2));

        // Multiplication
        assert_eq!(f1 * f2, Fraction::new(1, 6));
        assert_eq!(f1 * 2, Fraction::new(1, 1));

        // Division
        assert_eq!(f1 / f2, Fraction::new(3, 2));
        assert_eq!(f1 / 2, Fraction::new(1, 4));

        // Negation
        assert_eq!(-f1, Fraction::new(-1, 2));

        // Reciprocal
        assert_eq!(f1.inv(), Fraction::new(2, 1));
    }

    #[test]
    fn test_fraction_comparison() {
        let f1 = Fraction::new(1, 2);
        let f2 = Fraction::new(1, 3);
        let f3 = Fraction::new(2, 4);

        // Equality
        assert_eq!(f1, f3);
        assert_ne!(f1, f2);
        assert_eq!(Fraction::from(3), 3);
        assert_eq!(3, Fraction::from(3));

        // Ordering
        assert!(f1 > f2);
        assert!(f2 < f1);
        assert!(f1 >= f3);
        assert!(f1 <= f3);
        assert!(Fraction::new(3, 2) > 1);
        assert!(1 < Fraction::new(3, 2));
    }

    #[test]
    fn test_fraction_compound_assign() {
        let mut frac = Fraction::new(1, 2);

        frac += Fraction::new(1, 3);
        assert_eq!(frac, Fraction::new(5, 6));

        frac -= Fraction::new(1, 6);
        assert_eq!(frac, Fraction::new(2, 3));

        frac *= Fraction::new(3, 2);
        assert_eq!(frac, Fraction::new(1, 1));

        frac /= Fraction::new(2, 1);
        assert_eq!(frac, Fraction::new(1, 2));

        frac += 1;
        assert_eq!(frac, Fraction::new(3, 2));

        frac -= 1;
        assert_eq!(frac, Fraction::new(1, 2));

        frac *= 2;
        assert_eq!(frac, Fraction::new(1, 1));

        frac /= 2;
        assert_eq!(frac, Fraction::new(1, 2));
    }

    #[test]
    fn test_fraction_special_values() {
        // let zero = Fraction::zero();
        let zero = Fraction::new(0, 1);
        assert!(zero.is_zero());
        assert!(!zero.is_infinite());
        assert!(!zero.is_nan());

        let mut frac_zero = Fraction::new(1, 1);
        frac_zero.set_zero();
        assert!(frac_zero.is_zero());

        let inf = Fraction::new_raw(1, 0);
        assert!(inf.is_infinite());
        assert!(!inf.is_nan());

        let nan = Fraction::new_raw(0, 0);
        assert!(nan.is_nan());
        assert!(!nan.is_infinite());
    }

    #[test]
    fn test_fraction_cross_product() {
        let frac1 = Fraction::new(3, 4);
        let frac2 = Fraction::new(-5, 6);
        assert_eq!(frac1.cross(&frac2), 38);
    }

    #[test]
    fn test_fraction_abs() {
        let frac = Fraction::new(-3, 4);
        assert_eq!(frac.abs(), Fraction::new(3, 4));

        let frac = Fraction::new(3, -4);
        assert_eq!(frac.abs(), Fraction::new(3, 4));
    }

    #[test]
    fn test_fraction_increment_decrement() {
        let frac = Fraction::new(3, 2);

        assert_eq!(frac + 1, Fraction::new(5, 2));
        assert_eq!(frac - 1, Fraction::new(1, 2));

        // assert_eq!(++frac, Fraction::new(5, 2));
        // assert_eq!(frac--, Fraction::new(5, 2));
        assert_eq!(frac, Fraction::new(3, 2));
    }

    // #[test]
    // fn test_fraction_with_different_types() {
    //     let f_u32 = Fraction::new(1u32, 2u32);
    //     assert_eq!(f_u32.numer(), &1);
    //     assert_eq!(f_u32.denom(), &2);

    //     let f_i64 = Fraction::new(-1i64, 2i64);
    //     assert_eq!(f_i64.numer(), &-1);
    //     assert_eq!(f_i64.denom(), &2);
    // }

    #[test]
    fn test_i8_signum_and_predicates() {
        let pos: Fraction<i8> = Fraction::new(3, 4);
        assert!(pos.is_positive());
        assert!(!pos.is_negative());
        assert_eq!(pos.signum(), Fraction::new(1i8, 1));

        let neg: Fraction<i8> = Fraction::new(-3, 4);
        assert!(!neg.is_positive());
        assert!(neg.is_negative());
        assert_eq!(neg.signum(), Fraction::new(-1i8, 1));

        let zero: Fraction<i8> = Fraction::new(0, 1);
        assert_eq!(zero.signum(), Fraction::new(0i8, 1));
    }

    #[test]
    fn test_i8_neg_and_set_nan() {
        let f: Fraction<i8> = Fraction::new(3, 4);
        assert_eq!(-f, Fraction::new(-3i8, 4));

        let mut nan: Fraction<i8> = Fraction::new(1, 2);
        nan.set_nan();
        assert!(nan.is_nan());
    }
}
