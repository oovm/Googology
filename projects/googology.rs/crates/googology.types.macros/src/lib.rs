//! Derives [`googology_types::diagnostic::Diagnostic`] for capability errors.
//!
//! The enum declares its stable prefix once; every variant derives its own wire
//! code from the variant name (or an explicit `code` override) and serializes
//! its named fields as the structured parameter object. A single-field variant
//! marked `transparent` delegates to the inner value, which lets a boundary
//! enum keep wrapping legacy failures without a second code table.

use proc_macro::TokenStream;
use proc_macro2::Span;
use quote::quote;
use syn::{Attribute, Data, DeriveInput, Fields, LitStr, parse_macro_input};

/// Derives the structured diagnostic trait, `Display` and `Error`.
#[proc_macro_derive(Diagnostic, attributes(diagnostic))]
pub fn derive_diagnostic(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as DeriveInput);
    match expand(input) {
        Ok(tokens) => tokens.into(),
        Err(error) => error.to_compile_error().into(),
    }
}

fn expand(input: DeriveInput) -> syn::Result<proc_macro2::TokenStream> {
    let name = &input.ident;
    let prefix = enum_prefix(&input.attrs)?;
    let Data::Enum(data) = &input.data else {
        return Err(syn::Error::new_spanned(&input, "Diagnostic can only be derived for enums"));
    };

    let mut code_arms = Vec::new();
    let mut param_arms = Vec::new();
    for variant in &data.variants {
        let ident = &variant.ident;
        let (explicit_code, absolute, transparent) = variant_options(&variant.attrs)?;
        if transparent {
            let Fields::Unnamed(fields) = &variant.fields else {
                return Err(syn::Error::new_spanned(variant, "a transparent variant needs one unnamed field"));
            };
            if fields.unnamed.len() != 1 {
                return Err(syn::Error::new_spanned(variant, "a transparent variant needs exactly one field"));
            }
            code_arms.push(quote! {
                Self::#ident(inner) => ::googology_types::diagnostic::Diagnostic::code(inner)
            });
            param_arms.push(quote! {
                Self::#ident(inner) => ::googology_types::diagnostic::Diagnostic::params(inner)
            });
            continue;
        }

        if absolute && explicit_code.is_none() {
            return Err(syn::Error::new_spanned(variant, "`absolute` needs an explicit `code`"));
        }
        let code = explicit_code.unwrap_or_else(|| LitStr::new(&kebab_case(&ident.to_string()), ident.span()));
        let full_code = match (&prefix, absolute) {
            (Some(prefix), false) => LitStr::new(&format!("{}/{}", prefix.value(), code.value()), Span::call_site()),
            _ => code,
        };

        let (code_pattern, param_pattern, params) = match &variant.fields {
            Fields::Unit => (quote! { Self::#ident }, quote! { Self::#ident }, quote! { ::serde_json::json!({}) }),
            Fields::Named(fields) => {
                let idents: Vec<_> =
                    fields.named.iter().map(|field| field.ident.clone().expect("a named field has an identifier")).collect();
                let entries = idents.iter().map(|field_ident| {
                    let key = LitStr::new(&field_ident.to_string(), field_ident.span());
                    quote! { #key: #field_ident }
                });
                (
                    quote! { Self::#ident { .. } },
                    quote! { Self::#ident { #(#idents),* } },
                    quote! { ::serde_json::json!({ #(#entries),* }) },
                )
            }
            Fields::Unnamed(_) => {
                return Err(syn::Error::new_spanned(
                    variant,
                    "a tuple variant needs #[diagnostic(transparent)] or named fields",
                ));
            }
        };
        code_arms.push(quote! { #code_pattern => #full_code });
        param_arms.push(quote! { #param_pattern => #params });
    }

    Ok(quote! {
        impl ::googology_types::diagnostic::Diagnostic for #name {
            fn code(&self) -> &'static str {
                match self { #(#code_arms),* }
            }
            fn params(&self) -> ::serde_json::Value {
                match self { #(#param_arms),* }
            }
        }
        impl ::core::fmt::Display for #name {
            fn fmt(&self, formatter: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                write!(
                    formatter,
                    "{}: {}",
                    ::googology_types::diagnostic::Diagnostic::code(self),
                    ::googology_types::diagnostic::Diagnostic::params(self)
                )
            }
        }
        impl ::std::error::Error for #name {}
    })
}

fn enum_prefix(attrs: &[Attribute]) -> syn::Result<Option<LitStr>> {
    for attr in attrs {
        if attr.path().is_ident("diagnostic") {
            let mut prefix = None;
            attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("prefix") {
                    prefix = Some(meta.value()?.parse()?);
                } else {
                    return Err(meta.error("unsupported diagnostic attribute"));
                }
                Ok(())
            })?;
            return Ok(prefix);
        }
    }
    Ok(None)
}

fn variant_options(attrs: &[Attribute]) -> syn::Result<(Option<LitStr>, bool, bool)> {
    let mut code = None;
    let mut absolute = false;
    let mut transparent = false;
    for attr in attrs {
        if attr.path().is_ident("diagnostic") {
            attr.parse_nested_meta(|meta| {
                if meta.path.is_ident("code") {
                    code = Some(meta.value()?.parse()?);
                } else if meta.path.is_ident("absolute") {
                    absolute = true;
                } else if meta.path.is_ident("transparent") {
                    transparent = true;
                } else {
                    return Err(meta.error("unsupported diagnostic attribute"));
                }
                Ok(())
            })?;
        }
    }
    Ok((code, absolute, transparent))
}

fn kebab_case(name: &str) -> String {
    let mut output = String::new();
    for (index, character) in name.chars().enumerate() {
        if character.is_ascii_uppercase() {
            if index > 0 {
                output.push('-');
            }
            output.push(character.to_ascii_lowercase());
        } else {
            output.push(character);
        }
    }
    output
}
