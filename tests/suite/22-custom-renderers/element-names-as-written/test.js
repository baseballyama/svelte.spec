import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.elements"],
	description: "Elements are created with createElement and the name as written, including case (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.deepEqual(state.trace.filter((t) => t.startsWith('createElement')), [
				'createElement boxGeometry',
				'createElement mesh-part',
				'createElement svg',
				'createElement circle'
			]);
			assert.equal(R.serialize(root), '<boxGeometry><mesh-part></mesh-part></boxGeometry> <svg><circle></circle></svg>');
			
	}
});
