import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.anchor"],
	description: "mount with a renderer and an anchor inserts the content before the anchor (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const before = r.createElement('before');
			const after = r.createElement('after');
			r.insert(root, before, null);
			r.insert(root, after, null);
			svelte.mount(module.Scene, { target: root, anchor: after, renderer: r });
			assert.equal(R.serialize(root), '<before></before><box>a</box><after></after>');
			
	}
});
