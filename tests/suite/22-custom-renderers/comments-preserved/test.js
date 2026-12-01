import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.comments"],
	description: "With preserveComments, HTML comments of the markup are created with createComment and their data (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { preserveComments: true, experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			const comments = [];
			const walk = (n) => { if (n.type === 'comment' && n.data !== '') comments.push(n.data); for (const c of n.children ?? []) walk(c); };
			walk(root);
			assert.deepEqual(comments, [' first ', 'second']);
			
	}
});
