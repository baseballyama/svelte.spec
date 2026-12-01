import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.no-node'],
	description: 'When host returns a connection whose node is absent or null, a comment created with the custom host renderer is inserted in its place, not a text node (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		for (const [Component, mod] of [[module.Scene, module.R2], [module.Scene3, module.R3]]) {
			const r = mod.default;
			mod.state.trace.length = 0;
			mod.state.connections.length = 0;
			const root = r.createFragment();
			const instance = svelte.mount(Component, { target: root, renderer: r });
			flushSync();
			const box = R.find(root, 'box');
			assert.equal(mod.state.connections.length, 1);
			assert.ok(box.children.length > 0);
			assert.ok(box.children.every((c) => c.type === 'comment'), 'only comments in the host element');
			assert.ok(!mod.state.trace.some((t) => t.startsWith('createText')), 'createText is not called');
			assert.equal(mod.state.connections[0].container.innerHTML.replace(/<!---->/g, ''), '<p>dom</p>');
			await svelte.unmount(instance);
			assert.equal(R.serialize(root), '');
			assert.equal(mod.state.open, 0);
		}
	}
});
