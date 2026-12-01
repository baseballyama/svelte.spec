import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.text"],
	description: "Text nodes have the same content as the text nodes the same markup produces in the DOM (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			const target = document.createElement('div');
			svelte.mount(module.Dom, { target });
			assert.equal(R.serialize(root), R.serializeDom(target));
			// each run of adjacent text and expression tags is a single text node
			assert.deepEqual(R.types(root).filter((t) => !t.startsWith('comment')), ['element', 'text', 'element', 'text', 'element']);
			assert.deepEqual(R.types(root.children.find((c) => c.type === 'element')), ['text']);
			
	}
});
