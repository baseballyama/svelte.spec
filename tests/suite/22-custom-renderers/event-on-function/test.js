import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.on"],
	description: "on() of svelte/events called while a custom renderer is current (in an attachment) adds the listener with the renderer addEventListener, passes this and the arguments through, and its returned function removes it with removeEventListener (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const box = R.find(root, 'box');
		assert.deepEqual(state.trace.filter((t) => t.includes('EventListener')), ['addEventListener box foo {"capture":true}']);
		R.fire(box, 'foo', 1, 2);
		assert.deepEqual(logs, [['box', 1, 2]]);
		instance.hide();
		flushSync();
		assert.deepEqual(state.trace.filter((t) => t.includes('EventListener')), ['addEventListener box foo {"capture":true}', 'removeEventListener box foo {"capture":true}']);
	}
});
