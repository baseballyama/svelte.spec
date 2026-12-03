import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.tree.text', 'renderer.tree.elements', 'markup.whitespace.removable', 'markup.whitespace.svg-text'],
	description: 'White space handling depends on element names in custom renderer content as in a DOM component: white-space-only text between the children of elements named svg, table, tr and select is removed, but kept as one space inside an element named text within svg, inside an element with a non-SVG name within svg, and inside other elements (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const kinds = (el) => R.types(el).filter((t) => !t.startsWith('comment'));
		const texts = (el) => el.children.filter((c) => c.type === 'text').map((c) => c.data);
		const [svg1, svg2, svg3] = R.findAll(root, 'svg');
		assert.deepEqual(kinds(svg1), ['element', 'element']);
		const div = R.findAll(root, 'div')[1];
		assert.deepEqual(kinds(div), ['element', 'text', 'element']);
		assert.deepEqual(texts(div), [' ']);
		assert.deepEqual(kinds(R.find(root, 'table')), ['element']);
		assert.deepEqual(kinds(R.find(root, 'tr')), ['element', 'element']);
		assert.deepEqual(kinds(R.find(root, 'select')), ['element', 'element']);
		assert.deepEqual(kinds(svg2), ['element']);
		const text = R.find(svg2, 'text');
		assert.deepEqual(kinds(text), ['element', 'text', 'element']);
		assert.deepEqual(texts(text), [' ']);
		assert.deepEqual(kinds(svg3), ['element']);
		const x = R.find(svg3, 'x');
		assert.deepEqual(kinds(x), ['element', 'text', 'element']);
		assert.deepEqual(texts(x), [' ']);
		// names are passed as written; no namespace changes them
		assert.equal(R.findAll(root, 'tbody').length, 0);
	}
});
