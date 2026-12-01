import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.blocks"],
	description: "if, each, key and await blocks render and update through the renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			let resolve;
			const promise = new Promise((f) => (resolve = f));
			const instance = svelte.mount(module.Scene, { target: root, renderer: r, props: { promise } });
			flushSync();
			const k = R.find(root, 'k');
			assert.equal(R.serialize(root), '<if><yes></yes></if> <each><i>a</i><i>b</i></each> <key><k>1</k></key> <await><p>pending</p></await>');
			instance.update();
			flushSync();
			resolve('done');
			await promise;
			await tick();
			assert.equal(R.serialize(root), '<if><no></no></if> <each><i>b</i><i>c</i></each> <key><k>2</k></key> <await><p>done</p></await>');
			assert.notEqual(R.find(root, 'k'), k);
			
	}
});
