import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.boundary"],
	description: "The pending snippet of a svelte:boundary in a component that uses a custom renderer is rendered through the renderer while an await expression is pending, then replaced by the content (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true, customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		let resolve;
		const promise = new Promise((f) => (resolve = f));
		svelte.mount(module.Scene, { target: root, renderer: r, props: { promise } });
		flushSync();
		assert.equal(R.serialize(root).trim(), '<loading></loading>');
		resolve('done');
		await promise;
		await new Promise((f) => setTimeout(f, 0));
		flushSync();
		assert.equal(R.serialize(root).trim(), '<v>done</v>');
	}
});
