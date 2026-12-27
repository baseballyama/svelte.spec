// SvelteKit 3 reads its configuration from the `sveltekit()` Vite plugin; a svelte.config.js
// file is rejected (config_file_unsupported), so everything lives here.
import adapter from '@sveltejs/adapter-static';
import { sveltekit } from '@sveltejs/kit/vite';
import { mdsvex } from 'mdsvex';
import path from 'node:path';
import process from 'node:process';
import * as compiler from '@rsvelte/rsvelte/compiler';
import { defineConfig } from 'vite';
import { spec_markdown } from './src/lib/markdown/plugin.js';

/** GitHub Pages serves the site under /svelte.spec; locally it is served at the root. */
const base = /** @type {'' | `/${string}`} */ (process.env.BASE_PATH ?? '');

/** the repository root, which holds spec/ */
const root = path.resolve(import.meta.dirname, '..');

export default defineConfig({
	// the components compiled from spec/ use the svelte of the site, not the reference version of the repository root
	resolve: { dedupe: ['svelte'] },
	server: { fs: { allow: [root] } },
	plugins: [
		mdsvex({
			extensions: ['.md'],
			plugins: [spec_markdown()],
			highlight: { on_unknown_language: 'plain' }
		}),
		sveltekit({
			compiler,
			extensions: ['.svelte', '.md'],
			adapter: adapter({
				pages: 'build',
				assets: 'build',
				fallback: '404.html',
				strict: true
			}),
			paths: { base },
			prerender: {
				entries: ['*', '/grammar', '/coverage'],
				handleHttpError: 'fail',
				handleMissingId: 'warn'
			}
		})
	]
});
