import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.boundary"],
	description: "A boundary in custom renderer content handles an error thrown by DOM content rendered inside it (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			flushSync();
			assert.equal(R.serialize(root).trim(), '<caught>from dom</caught>');
			assert.equal(state.open, 0);
			
	}
});
