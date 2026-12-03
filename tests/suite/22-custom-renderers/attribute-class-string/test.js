import { defineTest } from '#harness';

/** the classes of a class String, in order (the white space between them is implementation-defined) */
const tokens = (s) => String(s).split(/\s+/).filter(Boolean);

export default defineTest({
	spec: ["renderer.attr.class","renderer.css.scoping-class"],
	description: "class, class: directives and the scoping class are combined into one string passed to setAttribute; a nullish class is removed (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const [a, b, c, d] = R.findAll(root, 'box');
			assert.deepEqual(tokens(a.attributes.class).sort(), ['a', 'b']);
			assert.deepEqual(tokens(b.attributes.class).sort(), ['x', 'y', 'z']);
			assert.deepEqual(tokens(c.attributes.class), ['p']);
			assert.equal(typeof d.attributes.class, 'string');
			const classes = tokens(d.attributes.class);
			assert.equal(classes.length, 2);
			// the scoping class (whose name is implementation-defined) is added to s
			assert.ok(classes.includes('s'));
			instance.off();
			flushSync();
			assert.deepEqual(tokens(a.attributes.class).sort(), ['a', 'c']);
			assert.deepEqual(tokens(b.attributes.class), ['x']);
			assert.equal(r.hasAttribute(c, 'class'), false);
			
	}
});
