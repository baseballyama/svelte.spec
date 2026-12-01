import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.components","renderer.cross.when"],
	description: "A component that uses the current renderer is rendered in place, without a crossing (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.equal(R.serialize(root), '<box><c>1</c></box> <c>2</c>');
			assert.equal(state.connections.length, 0);
			assert.equal(R.find(root, 'c').parent, R.find(root, 'box'));
			
	}
});
