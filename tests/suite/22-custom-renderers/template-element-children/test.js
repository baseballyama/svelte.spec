import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.template"],
	description: "The children of a template element are children of the element created for it (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.equal(R.serialize(root), '<template><x>1</x></template>');
			
	}
});
