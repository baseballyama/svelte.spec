import { defineTest } from '#harness';

/** the declarations of a style string, as trimmed `name: value` strings with normalized spacing */
const decl = (s) =>
	s
		.split(';')
		.map((d) => d.trim().replace(/\s*:\s*/, ': ').replace(/\s+/g, ' '))
		.filter(Boolean);

export default defineTest({
	spec: ['renderer.attr.style', 'renderer.attr.update'],
	description: 'The style attribute and style: directives (including |important) are recombined into one string whenever a directive or the attribute changes; a directive whose value becomes nullish drops its declaration; an element whose only declaration disappears has its style attribute removed, and set again when it reappears (client only: the components are mounted with the renderer option)',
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
		const box = R.find(root, 'box');
		const only = R.find(root, 'only');
		const important = 'font-weight: bold !important';
		assert.deepEqual(decl(box.attributes.style), ['margin: 0', 'color: red', '--size: 1', important]);
		assert.deepEqual(decl(only.attributes.style), ['color: red']);

		instance.toggleColor();
		flushSync();
		assert.deepEqual(decl(box.attributes.style), ['margin: 0', '--size: 1', important]);
		assert.equal(r.hasAttribute(only, 'style'), false);

		instance.grow();
		flushSync();
		assert.deepEqual(decl(box.attributes.style), ['margin: 0', '--size: 2', important]);

		instance.toggleColor();
		flushSync();
		assert.deepEqual(decl(box.attributes.style), ['margin: 0', 'color: red', '--size: 2', important]);
		assert.deepEqual(decl(only.attributes.style), ['color: red']);

		instance.toggleBase();
		flushSync();
		assert.deepEqual(decl(box.attributes.style), ['padding: 1px', 'color: red', '--size: 2', important]);
	}
});
