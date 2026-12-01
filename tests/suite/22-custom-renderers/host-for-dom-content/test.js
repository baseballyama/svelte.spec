import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.host","renderer.cross.parent","renderer.cross.node","renderer.cross.container"],
	description: "A component that renders to the DOM inside content of a custom renderer that has host is rendered across a crossing created by host (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
			svelte.mount(module.Scene, { target: root, renderer: r });
			assert.deepEqual(state.connections.map((c) => c.kind), ['host']);
			const { context } = state.connections[0];
			assert.deepEqual(Object.keys(context).sort(), ['anchor', 'guest', 'parent']);
			assert.equal(context.guest, null);
			assert.equal(context.parent, R.find(root, 'box'));
			assert.equal(context.anchor.type, 'comment');
			const host = R.find(root, 'dom-host');
			assert.equal(host.parent, R.find(root, 'box'));
			assert.ok(host.dom.querySelector('p') instanceof HTMLParagraphElement);
			assert.equal(R.serialize(root), '<box><dom-host><p>dom</p></dom-host></box>');
			
	}
});
