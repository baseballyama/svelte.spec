import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.text-value","renderer.attr.boolean"],
	description: "A text value is passed as a string, a value with a single expression tag (quoted or not) as the value of the expression, a mixed value as the concatenated string, and an attribute without a value as the empty string or true (client only: the components are mounted with the renderer option)",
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
			const { c, ...rest } = box.attributes;
			assert.ok(c === '' || c === true);
			assert.deepEqual(rest, { a: 'x', b: '', d: 1, e: 'a1b1' });
			instance.inc();
			flushSync();
			assert.deepEqual({ ...box.attributes, c: undefined }, { a: 'x', b: '', c: undefined, d: 2, e: 'a2b2' });
			
	}
});
