import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.handler-update"],
	description: "When the handler expression changes, the listener is not added again and the new handler is called (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const boxes = R.findAll(root, 'box');
			for (const box of boxes) R.fire(box, 'click');
			state.trace.length = 0;
			instance.swap();
			flushSync();
			assert.deepEqual(state.trace.filter((t) => t.includes('EventListener')), []);
			for (const box of boxes) R.fire(box, 'click');
			assert.deepEqual(logs, ['a', 'a', 'b', 'b']);
			
	}
});
