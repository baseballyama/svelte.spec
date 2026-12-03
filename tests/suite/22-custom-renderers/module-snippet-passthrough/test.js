import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.snippet.owner', 'renderer.cross.when'],
	description: 'A snippet exported from the module script of a DOM component, passed by a component that uses a custom renderer to a DOM component, is rendered in place by the DOM component (its renderer is the current one): only the crossing of the DOM component is created (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.deepEqual(state.connections.map((c) => c.kind), ['host']);
		const container = R.find(root, 'dom-host').dom;
		assert.equal(container.innerHTML.replace(/<!--[^>]*-->/g, ''), '<div><span>hello world</span></div>');
		assert.ok(container.querySelector('span') instanceof HTMLSpanElement);
	}
});
