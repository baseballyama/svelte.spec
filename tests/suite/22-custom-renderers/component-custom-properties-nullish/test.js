import { defineTest } from '#harness';

/** the declarations of a style String, spacing around ':' normalized; display: contents first, then the custom properties as a set */
const decl = (s) => {
	const d = String(s)
		.split(';')
		.map((x) => x.trim())
		.filter(Boolean)
		.map((x) => x.slice(0, x.indexOf(':')).trim() + ': ' + x.slice(x.indexOf(':') + 1).trim());
	return [d[0], ...d.slice(1).sort()];
};
const sorted = (list) => [list[0], ...list.slice(1).sort()];

export default defineTest({
	spec: ['renderer.attr.custom-properties', 'renderer.attr.custom-properties-wrapper', 'css.custom-property.nullish'],
	description: 'A custom property whose value becomes null, undefined or the empty string is left out of the style of the svelte-css-wrapper element, and is added again when it gets a value (client only: the components are mounted with the renderer option)',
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
		const wrapper = R.find(root, 'svelte-css-wrapper');
		assert.ok(wrapper);
		assert.deepEqual(decl(wrapper.attributes.style), sorted(['display: contents', '--color: red', '--size: 2px']));
		for (const value of [null, 'blue', undefined, 'green', '']) {
			instance.set(value);
			flushSync();
			const expected = value ? ['display: contents', `--color: ${value}`, '--size: 2px'] : ['display: contents', '--size: 2px'];
			assert.deepEqual(decl(wrapper.attributes.style), sorted(expected), String(value));
		}
		assert.equal(R.find(root, 'svelte-css-wrapper'), wrapper);
	}
});
