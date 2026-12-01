import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.svelte-element"],
	description: "svelte:element creates an element named after the value of this, and recreates it when the value changes (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			assert.equal(R.serialize(root).trim(), '<first a="[number 1]">x</first>');
			instance.change();
			flushSync();
			assert.equal(R.serialize(root).trim(), '<second a="[number 1]">x</second>');
			
	}
});
