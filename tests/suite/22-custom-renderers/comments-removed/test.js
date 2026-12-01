import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.comments"],
	description: "Without preserveComments, HTML comments of the markup are not rendered (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			const walk = (n) => { assert.ok(n.type !== 'comment' || n.data === ''); for (const c of n.children ?? []) walk(c); };
			walk(root);
			assert.deepEqual(R.types(R.find(root, 'box')), []);
			
	}
});
