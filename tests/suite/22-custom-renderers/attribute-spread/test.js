import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.spread","renderer.attr.name-case"],
	description: "Spread attributes are set with setAttribute under their own names; a property that disappears is removed (client only: the components are mounted with the renderer option)",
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
			assert.deepEqual(Object.keys(box.attributes).sort(), ['Static', 'data-x', 'fooBar', 'obj']);
			assert.equal(box.attributes.fooBar, 1);
			assert.deepEqual(box.attributes.obj, { a: 1 });
			instance.update();
			flushSync();
			assert.deepEqual(Object.keys(box.attributes).sort(), ['Static', 'fooBar']);
			assert.equal(box.attributes.fooBar, 2);
			
	}
});
