import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.error"],
	description: "Rendering content of a custom renderer without embed inside content of a custom renderer without host throws renderer_cannot_cross (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	runtimeError: 'renderer_cannot_cross',
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const r2 = module.R2.default;
			svelte.mount(module.Scene, { target: r2.createFragment(), renderer: r2 });
			
	}
});
