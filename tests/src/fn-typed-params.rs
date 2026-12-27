//@ [!lean] skip
//! Function types whose parameters are themselves functions: we must print
//! `(a -> b) -> c`, not `a -> b -> c`.

/// Using a constructor as a function makes us declare `FnOnce::call_once` for
/// the type of the constructor: its first parameter is a function.
pub fn map_some(r: Result<i64, u8>) -> Result<Option<i64>, u8> {
    r.map(Some)
}
