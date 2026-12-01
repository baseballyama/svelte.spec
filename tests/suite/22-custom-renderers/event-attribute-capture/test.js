import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.capture"],
	description: "An event attribute whose name ends with capture adds a listener for the type without the suffix, with capture: true in the options (client only: the components are mounted with the renderer option)",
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
			assert.deepEqual(Object.keys(box.listeners).sort(), ['click', 'gotpointercapture']);
			assert.equal(box.listeners.click[0].options.capture, true);
			assert.ok(!box.listeners.gotpointercapture[0].options?.capture);
			R.fire(box, 'click');
			assert.deepEqual(logs, ['capture']);
			
	}
});
