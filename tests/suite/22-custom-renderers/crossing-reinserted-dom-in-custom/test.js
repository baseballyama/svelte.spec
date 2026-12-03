import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.teardown', 'renderer.cross.node', 'renderer.cross.per-instance', 'renderer.cross.reactivity'],
	description: 'DOM content inside custom renderer content that is removed by an if block is removed from its DOM container and its host node from the host tree, and destroy is called; when shown again a new crossing is created (host is called again) and its host node is inserted at the same position, before the following sibling (client only: the components are mounted with the renderer option)',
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
		assert.equal(R.serialize(root), '<custom><dom-host><div>hello</div></dom-host><after></after></custom>');
		const div = R.find(root, 'dom-host').dom.querySelector('div');

		instance.toggle();
		flushSync();
		assert.equal(R.serialize(root), '<custom><after></after></custom>');
		assert.equal(state.open, 0);
		assert.equal(div.parentNode, null);
		assert.equal(R.find(root, 'dom-host'), undefined);

		instance.set('again');
		instance.toggle();
		flushSync();
		assert.equal(state.connections.length, 2);
		assert.equal(state.open, 1);
		assert.equal(R.serialize(root), '<custom><dom-host><div>again</div></dom-host><after></after></custom>');

		instance.set('updated');
		flushSync();
		assert.equal(R.serialize(root), '<custom><dom-host><div>updated</div></dom-host><after></after></custom>');
		await svelte.unmount(instance);
		assert.equal(state.open, 0);
		assert.equal(R.serialize(root), '');
	}
});
