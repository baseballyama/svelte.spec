import { defineTest } from '#harness';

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
			assert.equal(a.attributes.class, 'a b');
			assert.equal(b.attributes.class, 'x y z');
			assert.equal(c.attributes.class, 'p');
			assert.equal(typeof d.attributes.class, 'string');
			const classes = d.attributes.class.split(' ');
			assert.equal(classes.length, 2);
			assert.equal(classes[0], 's');
			assert.match(classes[1], /^\S+$/);
			instance.off();
			flushSync();
			assert.equal(a.attributes.class, 'a c');
			assert.equal(b.attributes.class, 'x');
			assert.equal(r.hasAttribute(c, 'class'), false);
			
	}
});
