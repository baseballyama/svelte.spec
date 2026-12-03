import { defineTest } from '#harness';

/** the declarations of a style String, with the spacing around ':' normalized */
const decls = (s) =>
	String(s)
		.split(';')
		.map((d) => d.trim())
		.filter(Boolean)
		.map((d) => d.slice(0, d.indexOf(':')).trim() + ': ' + d.slice(d.indexOf(':') + 1).trim());

export default defineTest({
	spec: ['renderer.attr.custom-properties', 'renderer.attr.custom-properties-wrapper', 'renderer.tree.elements'],
	description: 'The namespace inferred from element names (and the namespace option) decides the custom property wrapper in custom renderer content: in HTML positions (an element with a non-SVG name inside svg, foreignObject, namespace="svg" with a non-SVG sibling) it is svelte-css-wrapper whose style begins with display: contents; in SVG positions (inside svg, at a top level of SVG names, namespace="svg" alone) only the presence of one wrapper element with the custom properties is checked, since its name and display: contents are implementation-defined (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const inner = (root, n) => R.findAll(root, 'inner').find((el) => el.attributes.n === n);

		/** HTML position: svelte-css-wrapper, display: contents first, then the custom properties (as a set) */
		const html = (root, n, parentName, expected) => {
			const wrapper = inner(root, n).parent;
			assert.equal(wrapper.name, 'svelte-css-wrapper', n);
			assert.equal(wrapper.parent.name, parentName, n);
			const d = decls(wrapper.attributes.style);
			assert.equal(d[0], 'display: contents', n);
			assert.deepEqual(d.slice(1).sort(), expected, n);
		};
		/** SVG position: one wrapper element (name implementation-defined) with the custom properties */
		const svg = (root, n, parent, expected) => {
			const wrapper = inner(root, n).parent;
			assert.equal(wrapper.type, 'element', n);
			assert.notEqual(wrapper.name, 'inner', n);
			assert.equal(wrapper.parent, parent, n);
			const d = decls(wrapper.attributes.style).filter((x) => x !== 'display: contents');
			assert.deepEqual(d.sort(), expected, n);
			return wrapper;
		};

		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const [svgEl] = R.findAll(root, 'svg');
		const wrapper = svg(root, 'svg', svgEl, ['--color: red']);
		svg(root, 'top', root, ['--size: 2px']);
		html(root, 'x', 'x', ['--color: blue']);
		html(root, 'fo', 'foreignObject', ['--color: green']);
		instance.set('purple');
		flushSync();
		assert.equal(svg(root, 'svg', svgEl, ['--color: purple']), wrapper);

		const root2 = r.createFragment();
		svelte.mount(module.SceneNs, { target: root2, renderer: r });
		flushSync();
		svg(root2, 'ns', root2, ['--size: 3px']);

		const root3 = r.createFragment();
		svelte.mount(module.SceneNsHtml, { target: root3, renderer: r });
		flushSync();
		const w3 = inner(root3, 'ns-html').parent;
		assert.equal(w3.name, 'svelte-css-wrapper');
		assert.equal(w3.parent, root3);
		const d3 = decls(w3.attributes.style);
		assert.deepEqual([d3[0], ...d3.slice(1).sort()], ['display: contents', '--size: 4px']);
	}
});
