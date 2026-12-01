import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.elements"],
	description: "Elements that DOM components treat specially (select with a value, customizable select content, option, selectedcontent, table rows, svg) are created as written, with no element added, removed or converted (client only: the components are mounted with the renderer option)",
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
		assert.equal(
			R.serialize(root).replace(/>\s+</g, '><'),
			'<select value="b"><button><selectedcontent></selectedcontent></button><option value="a"><span>Rich</span> A</option><option value="b">B</option></select><table><tr><td>cell</td></tr></table><svg><circle r="1"></circle></svg><input type="checkbox"></input>'
		);
		assert.deepEqual(
			state.trace.filter((t) => t.startsWith('createElement')),
			['select', 'button', 'selectedcontent', 'option', 'span', 'option', 'table', 'tr', 'td', 'svg', 'circle', 'input'].map((n) => 'createElement ' + n)
		);
	}
});
