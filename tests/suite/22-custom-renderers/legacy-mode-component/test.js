import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.legacy"],
	description: "Legacy-mode components, including reactive statements and slots, render through the renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r, props: { a: 2 } });
			assert.equal(R.serialize(root), '<l>2 4<n slot="named">named</n>fallback</l>');
			instance.$set?.({ a: 3 });
			
	}
});
