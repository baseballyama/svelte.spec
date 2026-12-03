import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.string', 'props.id.unique', 'renderer.construct.components'],
	description: '$props.id() works in components that use a custom renderer: every instance, also across two mounts, receives a distinct string (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		svelte.mount(module.Scene, { target: root, renderer: r });
		svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const ids = R.findAll(root, 'box').map((b) => b.attributes.id);
		assert.equal(ids.length, 6);
		for (const id of ids) assert.equal(typeof id, 'string');
		assert.equal(new Set(ids).size, 6);
	}
});
