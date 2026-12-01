import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.event.spread"],
	description: "Event handlers in spread attributes add listeners; a handler that becomes nullish is removed with removeEventListener (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const box = R.find(root, 'box');
			assert.deepEqual(Object.keys(box.listeners).sort(), ['click', 'keydown', 'thing']);
			assert.equal(box.listeners.keydown[0].options.capture, true);
			assert.deepEqual(Object.keys(box.attributes), []);
			R.fire(box, 'click');
			R.fire(box, 'thing');
			instance.update();
			flushSync();
			assert.ok(state.trace.includes('removeEventListener box thing {}'));
			assert.ok(state.trace.some((t) => t.startsWith('removeEventListener box keydown')));
			R.fire(box, 'thing');
			R.fire(box, 'click');
			assert.deepEqual(logs, ['click', 'thing', 'click']);
			
	}
});
