import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.boundary"],
	description: "svelte:boundary in a component that uses a custom renderer renders its failed snippet through the renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			assert.equal(R.serialize(root).trim(), '<content>fine</content>');
			instance.boom();
			flushSync();
			assert.equal(R.serialize(root).trim(), '<failed>oops</failed>');
			R.fire(R.find(root, 'failed'), 'click');
			flushSync();
			assert.equal(R.serialize(root).trim(), '<content>fine</content>');
			
	}
});
