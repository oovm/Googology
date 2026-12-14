/**
 * Build and release configuration for OpenGoogology.
 *
 * Pure literals only: `wae` parses this file statically and never executes it.
 * Build order is fixed: native → ts → staging.
 *
 * `@sxo/googology` resolves the platform addon without environment variables;
 * the native crate `gog-napi` is built and staged into `projects/googology.ts/platforms/googology-*`.
 */
import { defineConfig } from '@wae/wae';

export default defineConfig({
    native: {
        crate: 'gog-napi',
        cdylib: 'gog_napi',
        targets: [
            {
                platform: 'win32',
                arch: 'x64',
                triple: 'x86_64-pc-windows-msvc',
                package: '@sxo/googology-win32-x64',
                nodeFile: 'gog.win32-x64.node',
                dir: 'projects/googology.ts/platforms/googology-win32-x64',
            },
            {
                platform: 'darwin',
                arch: 'x64',
                triple: 'x86_64-apple-darwin',
                package: '@sxo/googology-darwin-x64',
                nodeFile: 'gog.darwin-x64.node',
                dir: 'projects/googology.ts/platforms/googology-darwin-x64',
            },
            {
                platform: 'darwin',
                arch: 'arm64',
                triple: 'aarch64-apple-darwin',
                package: '@sxo/googology-darwin-arm64',
                nodeFile: 'gog.darwin-arm64.node',
                dir: 'projects/googology.ts/platforms/googology-darwin-arm64',
            },
            {
                platform: 'linux',
                arch: 'x64',
                triple: 'x86_64-unknown-linux-gnu',
                package: '@sxo/googology-linux-x64',
                nodeFile: 'gog.linux-x64.node',
                dir: 'projects/googology.ts/platforms/googology-linux-x64',
            },
            {
                platform: 'linux',
                arch: 'arm64',
                triple: 'aarch64-unknown-linux-gnu',
                package: '@sxo/googology-linux-arm64',
                nodeFile: 'gog.linux-arm64.node',
                dir: 'projects/googology.ts/platforms/googology-linux-arm64',
            },
        ],
    },
    packages: [
        {
            name: '@sxo/googology-win32-x64',
            dir: 'projects/googology.ts/platforms/googology-win32-x64',
            os: ['win32'],
            cpu: ['x64'],
            main: 'gog.win32-x64.node',
        },
        {
            name: '@sxo/googology-darwin-x64',
            dir: 'projects/googology.ts/platforms/googology-darwin-x64',
            os: ['darwin'],
            cpu: ['x64'],
            main: 'gog.darwin-x64.node',
        },
        {
            name: '@sxo/googology-darwin-arm64',
            dir: 'projects/googology.ts/platforms/googology-darwin-arm64',
            os: ['darwin'],
            cpu: ['arm64'],
            main: 'gog.darwin-arm64.node',
        },
        {
            name: '@sxo/googology-linux-x64',
            dir: 'projects/googology.ts/platforms/googology-linux-x64',
            os: ['linux'],
            cpu: ['x64'],
            main: 'gog.linux-x64.node',
        },
        {
            name: '@sxo/googology-linux-arm64',
            dir: 'projects/googology.ts/platforms/googology-linux-arm64',
            os: ['linux'],
            cpu: ['arm64'],
            main: 'gog.linux-arm64.node',
        },
    ],
    wasm: {
        dir: 'projects/googology.rs/exports/googology.wasm',
        outName: 'gog_wasm',
        outDir: 'target/googology-wasm',
        target: 'web',
        stage: 'projects/googology.ts/platforms/googology-unknown-wasm32/pkg',
        smoke: 'projects/googology.ts/platforms/googology-unknown-wasm32/tests/smoke.mjs',
    },
    build: {
        ts: { packages: ['@sxo/googology'] },
        outputs: ['projects/googology.ts/packages/googology/dist/cli.js', 'projects/googology.ts/packages/googology/dist/index.js'],
    },
});
