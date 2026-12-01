import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.unmount"],
	description: "unmount removes every node that the instance inserted into the target, and nothing else (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const pre = r.createElement('pre');
			r.insert(root, pre, null);
			const instance = svelte.mount(module.Scene, { target: root, renderer: r });
			instance.toggle();
			flushSync();
			instance.toggle();
			flushSync();
			assert.equal(R.serialize(root), '<pre></pre><box>a</box> <box>b</box>');
			await svelte.unmount(instance);
			assert.deepEqual(R.types(root), ['element']);
			assert.equal(root.children[0], pre);
			
	}
});
