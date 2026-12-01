import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.target"],
	description: "mount with a renderer inserts the content at the end of the target, using the renderer (client only: the components are mounted with the renderer option)",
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
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.equal(R.serialize(root), '<pre></pre><box>a</box> <box>b</box>');
			
	}
});
