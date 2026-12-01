import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.identity"],
	description: "Mounting with a renderer that is not the renderer of the component renders the component across a crossing whose host is the given renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const r2 = module.R2.default;
			const target = r2.createFragment();
			svelte.mount(module.Scene, { target, renderer: r2 });
			assert.deepEqual(state.connections.map((c) => c.kind), ['embed']);
			assert.equal(state.connections[0].context.host, r2);
			assert.equal(R.serialize(target), '<foreign-root><box>x</box></foreign-root>');
			
	}
});
