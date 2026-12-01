import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.effects"],
	description: "Effects, lifecycle functions and teardown run as with the DOM (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			flushSync();
			instance.inc();
			flushSync();
			await svelte.unmount(instance);
			assert.deepEqual(logs, [['pre', 0], ['effect', 0], 'mount', ['pre', 1], ['teardown', 0], ['effect', 1], ['teardown', 1], 'destroy']);
			
	}
});
