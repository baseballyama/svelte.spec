import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.props-exports"],
	description: "props, exports and reactivity work as with the DOM when mounting with a renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Scene, { target: root, renderer: r, props: { label: 'a', count: 1 } });
			assert.equal(R.serialize(root), '<box>a: 1</box>');
			assert.equal(instance.kind, 'scene');
			instance.inc();
			flushSync();
			assert.equal(R.serialize(root), '<box>a: 2</box>');
			
	}
});
