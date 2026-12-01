import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.value-as-is"],
	description: "Attribute values are passed to setAttribute as they are, without conversion to strings (client only: the components are mounted with the renderer option)",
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
			assert.equal(box.attributes.num, 1);
			assert.deepEqual(box.attributes.arr, [1, 2]);
			assert.equal(box.attributes.obj, instance.obj);
			assert.equal(box.attributes.fn, instance.fn);
			assert.equal(box.attributes.yes, true);
			assert.equal(box.attributes.no, false);
			assert.equal(box.attributes.zero, 0);
			assert.equal(box.attributes.str, 's');
			assert.equal(box.attributes.big, 10n);
			
	}
});
