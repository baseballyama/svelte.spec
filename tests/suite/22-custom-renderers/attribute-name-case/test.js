import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.attr.name-case"],
	description: "Attribute names are passed as written, without lowercasing (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.deepEqual(Object.keys(R.find(root, 'box').attributes).sort(), ['XY', 'castShadow', 'data-Mixed', 'receiveShadow']);
			
	}
});
