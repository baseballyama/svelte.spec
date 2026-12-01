import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.async"],
	description: "await expressions work in a component that uses a custom renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true, customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			let resolve;
			const promise = new Promise((f) => (resolve = f));
			svelte.mount(module.Scene, { target: root, renderer: r, props: { promise } });
			assert.equal(R.serialize(root), '');
			resolve(3);
			await promise;
			await new Promise((f) => setTimeout(f, 0));
			flushSync();
			assert.equal(R.serialize(root), '<a>3</a>');
			
	}
});
