//! BigInt entry points of the host Node-API runtime.
//!
//! The `wae` facade does not load the BigInt symbols, so this module resolves
//! them from the host process once. Mathematical integers cross the Node
//! boundary as `bigint`; they are never rounded through `f64`.

use std::sync::OnceLock;

use wae::{
    Env, Error, JsValue, Result,
    sys::{napi_env, napi_status, napi_value},
};

type CreateBigintUint64 = unsafe extern "C" fn(napi_env, u64, *mut napi_value) -> napi_status;
type GetBigintUint64 = unsafe extern "C" fn(napi_env, napi_value, *mut u64, *mut bool) -> napi_status;

struct Symbols {
    create: CreateBigintUint64,
    get: GetBigintUint64,
}

static SYMBOLS: OnceLock<Option<Symbols>> = OnceLock::new();

fn symbols() -> Result<&'static Symbols> {
    SYMBOLS
        .get_or_init(|| unsafe { load() })
        .as_ref()
        .ok_or_else(|| Error::new("native/unavailable: the host does not expose the Node-API BigInt entry points"))
}

unsafe fn load() -> Option<Symbols> {
    let library = host()?;
    let create = unsafe { *library.get::<CreateBigintUint64>(b"napi_create_bigint_uint64\0").ok()? };
    let get = unsafe { *library.get::<GetBigintUint64>(b"napi_get_value_bigint_uint64\0").ok()? };
    std::mem::forget(library);
    Some(Symbols { create, get })
}

#[cfg(windows)]
type HostLibrary = libloading::os::windows::Library;

#[cfg(unix)]
type HostLibrary = libloading::os::unix::Library;

#[cfg(windows)]
fn host() -> Option<HostLibrary> {
    use libloading::os::windows::Library;
    Library::this()
        .ok()
        .or_else(|| Library::open_already_loaded("libnode").ok())
        .or_else(|| Library::open_already_loaded("node").ok())
}

#[cfg(unix)]
fn host() -> Option<HostLibrary> {
    Some(libloading::os::unix::Library::this())
}

/// Creates one JS `bigint` from a `u64`.
pub fn create(env: Env, value: u64) -> Result<JsValue> {
    let symbols = symbols()?;
    let mut out = std::ptr::null_mut();
    let status = unsafe { (symbols.create)(env.raw(), value, &mut out) };
    if status != 0 {
        return Err(Error::new(format!("native/error: napi_create_bigint_uint64 returned {status}")));
    }
    Ok(JsValue::from_raw(env, out))
}

/// Reads one JS `bigint` as a `u64`, rejecting lossy or negative values.
pub fn read(value: JsValue) -> Result<u64> {
    let symbols = symbols()?;
    let mut out = 0u64;
    let mut lossless = false;
    let status = unsafe { (symbols.get)(value.env().raw(), value.raw(), &mut out, &mut lossless) };
    if status != 0 {
        return Err(Error::new(format!("native/argument-invalid: napi_get_value_bigint_uint64 returned {status}")));
    }
    if !lossless {
        return Err(Error::new("native/argument-invalid: expected a bigint in the u64 range"));
    }
    Ok(out)
}
