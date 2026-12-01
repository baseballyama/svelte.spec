import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.text-update"],
	description: "When the value of a text node changes, the text node is updated with setText (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			const text = R.find(root, 't').children[0];
			state.trace.length = 0;
			instance.inc();
			flushSync();
			assert.deepEqual(state.trace, ['setText "a 2 b"']);
			assert.equal(R.find(root, 't').children[0], text);
			assert.equal(text.data, 'a 2 b');
			
	}
});
