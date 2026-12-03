import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.no-node', 'renderer.cross.container'],
	description: 'When the guest embed returns a connection whose node is absent or null and the host is a custom renderer, a comment created with the host renderer (not a text node) is inserted in its place; the guest content is rendered into the container; unmount removes everything (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R, R2 } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Outer, { target: root, renderer: r });
		flushSync();
		assert.equal(R2.state.connections.length, 2);
		for (const box of R.findAll(root, 'box')) {
			assert.ok(box.children.length > 0);
			assert.ok(box.children.every((c) => c.type === 'comment'), 'only comments in the host element');
		}
		assert.deepEqual(R.emptyTexts(root), []);
		for (const { container } of R2.state.connections) {
			assert.equal(R.serialize(container), '<inner></inner>');
		}
		await svelte.unmount(instance);
		assert.equal(R.serialize(root), '');
		assert.equal(R2.state.open, 0);
		for (const { container } of R2.state.connections) assert.equal(R.serialize(container), '');
	}
});
