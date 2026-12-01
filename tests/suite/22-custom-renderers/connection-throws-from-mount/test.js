import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.connection-error"],
	description: "An exception thrown by embed or host is thrown by mount, and no node is inserted for the crossing (client only: the components are mounted with mount)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const { R2 } = module;
		// embed throws: a custom renderer component mounted into the DOM
		const target = document.createElement('div');
		assert.throws(() => svelte.mount(module.Scene, { target }), (e) => e === R2.error);
		assert.equal(target.children.length, 0);
		// host throws: a DOM component inside content of the custom renderer
		const root2 = R2.default.createFragment();
		assert.throws(() => svelte.mount(module.Scene, { target: root2, renderer: R2.default }), (e) => e === R2.error);
		assert.equal(R.findAll(root2, 'dom-host').length, 0);
	}
});
