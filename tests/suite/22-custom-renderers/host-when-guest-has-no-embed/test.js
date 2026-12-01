import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.host', 'renderer.cross.custom-in-custom'],
	description: 'When the guest renderer has no embed, the host renderer\'s host is called with the guest renderer (client only: mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert }) {
		const { svelte, R, R2 } = module;
		R.reset();
		const root = R.default.createFragment();
		svelte.mount(module.Outer, { target: root, renderer: R.default });
		assert.deepEqual(R.state.connections.map((c) => c.kind), ['host']);
		assert.equal(R.state.connections[0].context.guest, R2.default);
		assert.equal(R.serialize(root), '<outer><foreign-host><inner></inner></foreign-host></outer>');
	}
});
