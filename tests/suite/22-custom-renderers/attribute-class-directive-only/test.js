import { defineTest } from '#harness';

/** the classes of a class String, as a sorted set (the formatting of the String is implementation-defined) */
const tokens = (s) => [...new Set(String(s).split(/\s+/).filter(Boolean))].sort();

export default defineTest({
	spec: ['renderer.attr.class', 'renderer.attr.nullish'],
	description: 'An element with class: directives and no other classes has no class attribute while every directive is off; toggling a directive on, off and on again sets the class, removes the attribute and sets it again; a nullish class attribute combined with a directive yields only the directive class (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const [a, b] = R.findAll(root, 'box');
		assert.equal(r.hasAttribute(a, 'class'), false);
		assert.equal(r.hasAttribute(b, 'class'), false);
		for (const expected of ['active', null, 'active', null]) {
			instance.toggle();
			flushSync();
			for (const box of [a, b]) {
				if (expected === null) assert.equal(r.hasAttribute(box, 'class'), false);
				else assert.deepEqual(tokens(box.attributes.class), [expected]);
			}
		}
		instance.setClass('base');
		flushSync();
		assert.deepEqual(tokens(b.attributes.class), ['base']);
		instance.toggle();
		flushSync();
		assert.deepEqual(tokens(b.attributes.class), ['active', 'base']);
		instance.setClass(null);
		flushSync();
		assert.deepEqual(tokens(b.attributes.class), ['active']);
		instance.toggle();
		flushSync();
		assert.equal(r.hasAttribute(b, 'class'), false);
	}
});
