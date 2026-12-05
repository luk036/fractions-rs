//! Tests for functionality ported from the sibling C++ project
//! `../../cpp/fractions-cpp` (`fractions.hpp`, `extfractions.hpp` and
//! `pyfractions.hpp`).

use core::str::FromStr;

use fractions::extfractions::ExtFraction;
use fractions::pyfractions::PyFraction;
use fractions::{abs, const_gcd, gcd, gcd_recur, lcm, Fraction, ParseFractionError};

fn f(numer: i64, denom: i64) -> Fraction<i64> {
    Fraction::new(numer, denom)
}

// ---------------------------------------------------------------------------
// Free functions: abs / gcd / lcm
// ---------------------------------------------------------------------------

#[test]
fn port_free_math_functions() {
    assert_eq!(abs(-10), 10);
    assert_eq!(abs(10), 10);
    assert_eq!(abs(0), 0);
    assert_eq!(abs(3u32), 3);

    assert_eq!(gcd_recur(12, 8), 4);
    assert_eq!(gcd_recur(0, 8), 8);
    assert_eq!(gcd_recur(8, 0), 8);
    assert_eq!(gcd_recur(13, 5), 1);
    assert_eq!(gcd_recur(-12, 8), 4);

    assert_eq!(gcd(12, 8), 4);
    assert_eq!(gcd(0, 8), 8);
    assert_eq!(gcd(8, 0), 8);
    assert_eq!(gcd(0, 0), 0);
    assert_eq!(gcd(-12, 8), 4);
    assert_eq!(const_gcd(-12, -8), 4);

    assert_eq!(lcm(12, 8), 24);
    assert_eq!(lcm(0, 8), 0);
    assert_eq!(lcm(8, 0), 0);
    assert_eq!(lcm(0, 0), 0);
    assert_eq!(lcm(-12, 8), 24);
    assert_eq!(lcm(13, 5), 65);
}

// ---------------------------------------------------------------------------
// Constructors, accessors and predicates
// ---------------------------------------------------------------------------

#[test]
fn port_from_raw_and_accessors() {
    let a = Fraction::from_raw(10, 2);
    assert_eq!(a.numer(), &10);
    assert_eq!(a.denom(), &2);
    assert_eq!(a.numerator(), &10);
    assert_eq!(a.denominator(), &2);
    assert_eq!(a.as_integer_ratio(), (10, 2));

    let normalized = f(6, 8);
    assert_eq!(normalized.as_integer_ratio(), (3, 4));
    assert_eq!(f(-3, 4).as_integer_ratio(), (-3, 4));
    assert_eq!(f(4, 2).as_integer_ratio(), (2, 1));
}

#[test]
fn port_predicates() {
    assert!(f(3, 4).is_finite());
    assert!(!f(1, 0).is_finite());
    assert!(!f(0, 0).is_finite());

    assert!(f(4, 2).is_integer());
    assert!(f(-8, 4).is_integer());
    assert!(f(0, 1).is_integer());
    assert!(!f(1, 2).is_integer());
    assert!(!f(1, 0).is_integer());

    assert!(f(3, 4).is_positive());
    assert!(!f(3, 4).is_negative());
    assert!(f(-3, 4).is_negative());
    assert!(!f(-3, 4).is_positive());
    assert!(!f(0, 1).is_positive());
    assert!(!f(0, 1).is_negative());

    assert_eq!(f(3, 4).signum(), f(1, 1));
    assert_eq!(f(-3, 4).signum(), f(-1, 1));
    assert_eq!(f(0, 1).signum(), f(0, 1));

    // 0/0 must not count as one (C++ requires a non-zero numerator).
    assert!(!Fraction::<i64>::new_raw(0, 0).is_one());
}

#[test]
fn port_special_value_setters() {
    let mut v = f(5, 7);
    v.set_zero();
    assert!(v.is_zero());
    v.set_one();
    assert!(v.is_one());
    v.set_infinite();
    assert!(v.is_infinite());
    v.set_nan();
    assert!(v.is_nan());
}

// ---------------------------------------------------------------------------
// Display / FromStr (C++ stream output and parsing)
// ---------------------------------------------------------------------------

#[test]
fn port_display() {
    assert_eq!(format!("{}", f(3, 4)), "3/4");
    assert_eq!(format!("{}", f(-3, 4)), "-3/4");
    assert_eq!(format!("{}", f(5, 1)), "5");
    assert_eq!(format!("{}", f(-5, 1)), "-5");
    assert_eq!(format!("{}", f(0, 1)), "0");
    assert_eq!(format!("{}", f(1, 0)), "inf");
    assert_eq!(format!("{}", f(-1, 0)), "-inf");
    assert_eq!(format!("{}", Fraction::<i64>::new_raw(0, 0)), "nan");

    // Alternate form mirrors the C++ stream operators.
    assert_eq!(format!("{:#}", f(3, 4)), "(3/4)");
    assert_eq!(format!("{:#}", f(-3, 4)), "(-3/4)");
    assert_eq!(format!("{:#}", f(0, 1)), "(0/1)");
    assert_eq!(format!("{:#}", f(1, 1)), "(1/1)");
}

#[test]
fn port_from_str() {
    assert_eq!(Fraction::<i64>::from_str("3/4").unwrap(), f(3, 4));
    assert_eq!(Fraction::<i64>::from_str(" 6/8 ").unwrap(), f(3, 4));
    assert_eq!(Fraction::<i64>::from_str("5").unwrap(), f(5, 1));
    assert_eq!(Fraction::<i64>::from_str("-3").unwrap(), f(-3, 1));
    assert_eq!(
        Fraction::<i64>::from_str("INF").unwrap(),
        Fraction::new_raw(1, 0)
    );
    assert_eq!(
        Fraction::<i64>::from_str("-Infinity").unwrap(),
        Fraction::new_raw(-1, 0)
    );
    assert!(Fraction::<i64>::from_str("nan").unwrap().is_nan());

    let err: ParseFractionError = Fraction::<i64>::from_str("abc").unwrap_err();
    assert_eq!(err.message, "invalid integer");
    assert!(Fraction::<i64>::from_str("1/2/3").is_err());
}

// ---------------------------------------------------------------------------
// Utilities
// ---------------------------------------------------------------------------

#[test]
fn port_increment_decrement_and_unary() {
    let mut v = f(1, 2);
    v.increment();
    assert_eq!(v, f(3, 2));
    v.decrement();
    assert_eq!(v, f(1, 2));

    let mut zero = f(0, 1);
    zero.increment();
    assert_eq!(zero, f(1, 1));

    let mut one = f(1, 1);
    one.decrement();
    assert_eq!(one, f(0, 1));

    assert_eq!(-f(3, 4), f(-3, 4));
    assert_eq!(f(-3, 4).abs(), f(3, 4));
    assert_eq!(f(3, 4).inv(), f(4, 3));
    assert_eq!(f(3, 4).cross(&f(1, 2)), 2);
}

// ---------------------------------------------------------------------------
// pow
// ---------------------------------------------------------------------------

#[test]
fn port_pow() {
    assert_eq!(f(2, 3).pow(0), f(1, 1));
    assert_eq!(f(2, 3).pow(1), f(2, 3));
    assert_eq!(f(2, 3).pow(2), f(4, 9));
    assert_eq!(f(-2, 3).pow(2), f(4, 9));
    assert_eq!(f(-2, 3).pow(3), f(-8, 27));
    assert_eq!(f(2, 3).pow(-2), f(9, 4));
    assert_eq!(f(-2, 3).pow(-2), f(9, 4));

    assert_eq!(f(0, 1).pow(0), f(1, 1));
    assert!(f(0, 1).pow(-1).is_infinite());

    assert_eq!(f(1, 0).pow(0), f(1, 1));
    assert!(f(1, 0).pow(2).is_infinite());
    assert!(f(1, 0).pow(-1).is_zero());
    assert!(Fraction::<i64>::new_raw(0, 0).pow(2).is_nan());
}

// ---------------------------------------------------------------------------
// Conversions and rounding
// ---------------------------------------------------------------------------

#[test]
fn port_conversions_and_rounding() {
    assert_eq!(f(7, 3).to_int(), 2);
    assert_eq!(f(-7, 3).to_int(), -2);
    assert_eq!(f(0, 1).to_int(), 0);

    // Mirrors the C++ implementation: integer division, not mathematical floor.
    assert_eq!(f(7, 3).floor(), 2);
    assert_eq!(f(-7, 3).floor(), -2);

    assert_eq!(f(7, 3).ceil(), 3);
    assert_eq!(f(-7, 3).ceil(), -2);

    assert_eq!(f(5, 2).round(), 2);
    assert_eq!(f(7, 2).round(), 4);
    assert_eq!(f(3, 2).round(), 2);
    assert_eq!(f(1, 2).round(), 0);

    assert_eq!(f(35, 10).round_to(1), f(4, 1));
    assert_eq!(f(3567, 1000).round_to(2), f(4, 1));
    assert_eq!(f(35, 10).round_to(0), f(4, 1));
    assert_eq!(f(3567, 1000).round_to(-1), f(4, 1));

    assert_eq!(f(7, 3).trunc(), f(2, 1));
    assert_eq!(f(-7, 3).trunc(), f(-2, 1));
    assert_eq!(f(7, 3).fract(), f(1, 3));
    assert_eq!(f(-7, 3).fract(), f(-1, 3));

    let d = f(1, 3).to_double();
    assert!((d - 1.0 / 3.0).abs() < 1e-15);
    let g = f(1, 3).to_float();
    assert!((g - 1.0f32 / 3.0f32).abs() < 1e-6);
    assert!(f(1, 0).to_double().is_infinite());
    assert!(Fraction::<i64>::new_raw(0, 0).to_double().is_nan());
}

// ---------------------------------------------------------------------------
// floor_div and remainder
// ---------------------------------------------------------------------------

#[test]
fn port_floor_div() {
    let b = f(2, 3);
    assert_eq!(f(7, 3).floor_div(&b), 3);
    assert_eq!(f(-7, 3).floor_div(&b), -4);
    assert_eq!(f(7, 3).floor_div(&f(-2, 3)), -4);
    assert_eq!(f(-7, 3).floor_div(&f(-2, 3)), 3);
    assert_eq!(f(6, 3).floor_div(&b), 3);
}

#[test]
#[should_panic(expected = "Division by zero")]
fn port_floor_div_by_zero_panics() {
    let _ = f(1, 2).floor_div(&f(0, 1));
}

#[test]
fn port_remainder() {
    assert_eq!(f(7, 3) % f(2, 3), f(1, 3));
    assert_eq!(f(-7, 3) % f(2, 3), f(-1, 3));
    assert_eq!(f(7, 3) % f(-2, 3), f(1, 3));
    assert_eq!(f(6, 3) % f(2, 3), f(0, 1));

    let mut v = f(7, 3);
    v %= f(2, 3);
    assert_eq!(v, f(1, 3));

    // Zero divisor and NaN follow the crate's special-value convention.
    assert!((f(1, 2) % f(0, 1)).is_nan());
}

#[test]
fn port_scalar_left_arithmetic() {
    let a = f(1, 2);
    assert_eq!(1 + a, f(3, 2));
    assert_eq!(1 - a, f(1, 2));
    assert_eq!(2 * a, f(1, 1));
    assert_eq!(1 / a, f(2, 1));

    // Comparison with the integer on the left.
    assert!(1 > a);
    assert!(0 < a);
    assert!(1 >= a);
    assert!(0 <= a);
    assert!(1 != a);
    assert_eq!(1, f(1, 1));
}

// ---------------------------------------------------------------------------
// ExtFraction / PyFraction aliases
// ---------------------------------------------------------------------------

#[test]
fn port_ext_fraction_alias() {
    let a: ExtFraction<i32> = ExtFraction::new(1, 2);
    let b: ExtFraction<i32> = ExtFraction::new(1, 3);
    assert_eq!(a + b, ExtFraction::new(5, 6));
    assert_eq!(a - b, ExtFraction::new(1, 6));
    assert_eq!(a * b, ExtFraction::new(1, 6));
    assert_eq!(a / b, ExtFraction::new(3, 2));

    // C++ stream format: "(3/4)".
    assert_eq!(format!("{:#}", ExtFraction::new(3, 4)), "(3/4)");

    let mut c = ExtFraction::new(2, 3);
    c.reciprocal();
    assert_eq!(c, ExtFraction::new(3, 2));
    assert_eq!(abs(-7), 7);
}

#[test]
fn port_py_fraction_alias() {
    let v: PyFraction<i64> = PyFraction::new(6, 8);
    assert_eq!(v.numerator(), &3);
    assert_eq!(v.denominator(), &4);
    assert!(!v.is_integer());
    assert_eq!(v.as_integer_ratio(), (3, 4));

    let g: PyFraction<i64> = PyFraction::new(7, 3);
    assert_eq!(g.to_int(), 2);
    assert_eq!(format!("{}", g), "7/3");

    assert_eq!(
        PyFraction::<i64>::from_str("3/4").unwrap(),
        PyFraction::new(3, 4)
    );
}
