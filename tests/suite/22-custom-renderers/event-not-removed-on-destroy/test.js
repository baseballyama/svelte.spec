import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.no-remove-on-destroy"],
	description: "Listeners are not removed with removeEventListener when their element is removed (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			instance.hide();
			flushSync();
			assert.equal(R.findAll(root, 'box').length, 0);
			assert.deepEqual(state.trace.filter((t) => t.startsWith('removeEventListener')), []);
			
	}
});
