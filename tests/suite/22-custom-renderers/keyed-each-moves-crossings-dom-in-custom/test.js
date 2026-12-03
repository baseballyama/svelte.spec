import { defineTest } from '#harness';

const item = (x) => `<dom-host><div>${x}</div></dom-host>`;

export default defineTest({
	spec: ['renderer.cross.node', 'renderer.cross.per-instance', 'renderer.cross.teardown'],
	description: 'When a keyed each block in custom renderer content reorders items that are DOM components, the host nodes of their crossings are moved with the items (the same nodes, host is not called again); removing an item removes its host node and destroys only its crossing (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.equal(R.serialize(root), `<custom>${item('a')}${item('b')}${item('c')}</custom>`);
		const [a, b, c] = R.findAll(root, 'dom-host');
		instance.reverse();
		flushSync();
		assert.equal(R.serialize(root), `<custom>${item('c')}${item('b')}${item('a')}</custom>`);
		assert.deepEqual(R.findAll(root, 'dom-host'), [c, b, a]);
		assert.equal(state.connections.length, 3);
		instance.removeMiddle();
		flushSync();
		assert.equal(R.serialize(root), `<custom>${item('c')}${item('a')}</custom>`);
		assert.deepEqual(R.findAll(root, 'dom-host'), [c, a]);
		assert.equal(b.parent, null);
		assert.equal(state.open, 2);
	}
});
