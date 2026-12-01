import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.custom-in-custom', 'renderer.cross.embed', 'renderer.cross.reactivity'],
	description: 'Content of one custom renderer inside content of another is rendered across a crossing (client only: mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert, flushSync }) {
		const { svelte, R, R2 } = module;
		R.reset();
		const root = R2.default.createFragment();
		const instance = svelte.mount(module.Outer, { target: root, renderer: R2.default });
		assert.deepEqual(R.state.connections.map((c) => c.kind), ['embed']);
		assert.equal(R.state.connections[0].context.host, R2.default);
		assert.equal(R.serialize(root), '<outer><foreign-root><inner>1</inner></foreign-root></outer>');
		instance.inc();
		flushSync();
		assert.equal(R.serialize(root), '<outer><foreign-root><inner>2</inner></foreign-root></outer>');
	}
});
