import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.listener"],
	description: "An event attribute adds a listener with addEventListener, with the name without the on prefix; delegated event types are not delegated (client only: the components are mounted with the renderer option)",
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
			assert.deepEqual(Object.keys(box.listeners).sort(), ['MixedCase', 'click', 'myevent']);
			for (const type of ['click', 'myevent', 'MixedCase']) {
				assert.equal(box.listeners[type].length, 1);
				assert.equal(typeof box.listeners[type][0].handler, 'function');
				assert.ok(!box.listeners[type][0].options?.capture);
			}
			R.fire(box, 'click');
			R.fire(box, 'myevent');
			R.fire(box, 'MixedCase');
			flushSync();
			assert.equal(R.serialize(root), '<box>111</box>');
			
	}
});
