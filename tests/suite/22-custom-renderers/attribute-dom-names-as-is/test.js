import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.value-as-is","renderer.attr.name-case"],
	description: "Attribute names that are DOM properties or have special handling in DOM components (muted, hidden, readonly, xlink:href, innerHTML, textContent, srcObject) and attributes of elements whose names contain a hyphen are passed to setAttribute unconverted (client only: the components are mounted with the renderer option)",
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
		assert.deepEqual(box.attributes, { muted: true, hidden: false, 'xlink:href': 'x', readonly: true, innerHTML: 'h', textContent: 1, srcObject: { a: 1 } });
		assert.deepEqual(box.children, []);
		const el = R.find(root, 'my-el');
		assert.deepEqual(el.attributes, { prop: { a: 1 }, class: 'c' });
		assert.deepEqual(R.find(root, 'video').attributes, { muted: true, autoplay: true });
	}
});
