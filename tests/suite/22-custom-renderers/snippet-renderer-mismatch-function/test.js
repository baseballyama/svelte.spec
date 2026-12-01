import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.snippet.mismatch"],
	description: "Rendering a function that is not a snippet of a component compiled with the feature throws snippet_renderer_mismatch; a nullish snippet with optional chaining does not (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	runtimeError: 'snippet_renderer_mismatch',
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r, props: { snippet: () => {} } });
			
	}
});
