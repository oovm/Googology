//! OpenGoogology facade.
//!
//! This crate is the single entry point for the notation engine. It re-exports
//! `gog-core` and adds no rules of its own, so the Node-API and browser WASM
//! surfaces depend on one stable crate name instead of reaching into the core.

#![deny(missing_docs)]

pub use gog_core::*;
