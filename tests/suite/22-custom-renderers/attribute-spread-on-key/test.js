import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.attr.spread', 'event.spread.handler'],
	description:
		'On an element with a spread attribute, the key `on` is an event handler (of the event whose type is the empty String), not an attribute (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const box = R.find(root, 'box');
		assert.deepEqual(box.attributes, { o: 1 });
		assert.deepEqual(Object.keys(box.listeners), ['']);
	}
});
