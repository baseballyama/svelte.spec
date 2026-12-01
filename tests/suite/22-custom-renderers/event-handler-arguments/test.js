import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.arguments"],
	description: "The arguments and this value with which the renderer calls a listener are passed on to the handler (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			const box = R.find(root, 'box');
			R.fire(box, 'pick', 1, 'two', { three: 3 });
			R.fire(box, 'pick');
			assert.deepEqual(logs, [['box', [1, 'two', { three: 3 }]], ['box', []]]);
			
	}
});
