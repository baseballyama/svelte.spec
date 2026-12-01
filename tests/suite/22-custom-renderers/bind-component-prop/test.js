import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.construct.bind-component"],
	description: "bind: on a component works in a component that uses a custom renderer (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			flushSync();
			assert.equal(R.serialize(root), '<out>1 function</out> <c>1</c>');
			R.fire(R.find(root, 'c'), 'click');
			flushSync();
			assert.equal(R.serialize(root), '<out>2 function</out> <c>2</c>');
			
	}
});
