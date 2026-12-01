import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.style"],
	description: "style and style: directives are combined into one string passed to setAttribute; a nullish style is removed (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const [a, b] = R.findAll(root, 'box');
			assert.equal(typeof a.attributes.style, 'string');
			const decl = (s) => s.split(';').map((d) => d.trim()).filter(Boolean);
			assert.deepEqual(decl(a.attributes.style), ['color: red', 'width: 1px', '--size: 1']);
			assert.deepEqual(decl(b.attributes.style), ['a: b']);
			state.trace.length = 0;
			instance.update();
			flushSync();
			assert.deepEqual(decl(a.attributes.style), ['color: red', 'width: 2px', '--size: 2']);
			assert.equal(r.hasAttribute(b, 'style'), false);
			assert.equal(state.trace.filter((t) => t.startsWith('setAttribute box style')).length, 1);
			
	}
});
