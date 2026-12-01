import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.tree.elements"],
	description: "An element named noscript has no special meaning in a component that uses a custom renderer: its attributes, listeners and children are rendered (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.equal(R.serialize(root).replace(/>\s+</g, '><'), '<noscript a="[number 1]" b="s"><nos>x</nos>1</noscript><noScript><nos>y</nos></noScript>');
		assert.ok(state.trace.includes('addEventListener noscript click {}'));
	}
});
