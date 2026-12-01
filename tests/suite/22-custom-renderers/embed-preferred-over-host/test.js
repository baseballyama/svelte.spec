import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.embed', 'renderer.cross.host'],
	description: 'When the guest renderer has embed, embed is called (with the host renderer) and host is not (client only: mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert }) {
		const { svelte, R, R2 } = module;
		R.reset();
		R2.state.connections.length = 0;
		const root = R.default.createFragment();
		svelte.mount(module.Outer, { target: root, renderer: R.default });
		assert.deepEqual(R.state.connections.map((c) => c.kind), []);
		assert.deepEqual(R2.state.connections.map((c) => c.kind), ['embed']);
		const { context } = R2.state.connections[0];
		assert.equal(context.host, R.default);
		assert.equal(context.parent, R.find(root, 'outer'));
		assert.equal(R.serialize(root), '<outer><foreign-root><inner></inner></foreign-root></outer>');
	}
});
