import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.mount-dom-component"],
	description: "Mounting a component that renders to the DOM with a renderer and a target of that renderer renders it across a crossing (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			const instance = svelte.mount(module.Dom, { target: root, renderer: r });
			assert.deepEqual(state.connections.map((c) => c.kind + ' ' + c.context.guest), ['host null']);
			const host = R.find(root, 'dom-host');
			host.dom.querySelector('button').click();
			flushSync();
			assert.equal(R.serialize(root), '<dom-host><button>1</button></dom-host>');
			await svelte.unmount(instance);
			assert.deepEqual(root.children, []);
			assert.equal(state.open, 0);
			
	}
});
