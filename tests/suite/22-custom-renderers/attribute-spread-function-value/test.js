import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.spread","renderer.attr.value-as-is"],
	description: "A spread property whose value is a function that is not an event handler is passed to setAttribute as is (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const box = R.find(root, 'box');
		assert.equal(box.attributes.b, 2);
		assert.equal(typeof box.attributes.fn, 'function', 'a function-valued spread property is passed to setAttribute as is');
	}
});
