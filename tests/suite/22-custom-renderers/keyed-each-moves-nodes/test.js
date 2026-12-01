import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.keyed-each"],
	description: "A keyed each block moves the existing nodes of reordered items with insert (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const [one, two, three] = R.findAll(root, 'i');
			state.trace.length = 0;
			instance.reorder();
			flushSync();
			assert.deepEqual(R.findAll(root, 'i'), [three, one, two]);
			assert.deepEqual(state.trace.filter((t) => t.startsWith('createElement')), []);
			
	}
});
