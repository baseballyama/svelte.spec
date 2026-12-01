import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.style-static"],
	description: "A style attribute whose value is text, without style: directives, is set to its text, also when it is empty (client only: the components are mounted with the renderer option)",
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
		assert.deepEqual(R.find(root, 'box').attributes, { style: '' });
		assert.ok(!state.trace.includes('removeAttribute box style'));
		assert.deepEqual(R.find(root, 'box2').attributes, { style: 'color: red' });
	}
});
