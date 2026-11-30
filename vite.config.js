// SvelteKit 3 reads its configuration from the `sveltekit()` Vite plugin; a svelte.config.js
// file is rejected (config_file_unsupported), so everything lives here.
import adapter from '@sveltejs/adapter-static';
import { sveltekit } from '@sveltejs/kit/vite';
import { mdsvex } from 'mdsvex';
import process from 'node:process';
import { defineConfig } from 'vite';
import { spec_markdown } from './src/lib/markdown/plugin.js';

/** GitHub Pages serves the site under /svelte.spec; locally it is served at the root. */
const base = process.env.BASE_PATH ?? '';

export default defineConfig({
	plugins: [
		mdsvex({
			extensions: ['.md'],
			plugins: [spec_markdown()],
			highlight: { on_unknown_language: 'plain' }
		}),
		sveltekit({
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
