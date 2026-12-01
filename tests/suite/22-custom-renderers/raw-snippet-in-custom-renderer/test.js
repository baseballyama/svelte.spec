import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.snippet.raw"],
	description: "A snippet created with createRawSnippet that is rendered while a custom renderer is current throws invalid_snippet_in_custom_renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	runtimeError: 'invalid_snippet_in_custom_renderer',
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			flushSync();
			
	}
});
