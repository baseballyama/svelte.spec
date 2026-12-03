import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.snippet.owner', 'renderer.tree.text', 'renderer.tree.text-update', 'renderer.tree.markers'],
	description: 'A component whose only content is {@render children?.()} renders children that are only text (static, or with an expression tag that updates) as text nodes, and nothing for a missing children snippet; no crossing is created (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.equal(R.serialize(root), 'testn = 1');
		assert.deepEqual(R.emptyTexts(root), []);
		assert.deepEqual(state.connections, []);
		instance.inc();
		flushSync();
		assert.equal(R.serialize(root), 'testn = 2');
	}
});
