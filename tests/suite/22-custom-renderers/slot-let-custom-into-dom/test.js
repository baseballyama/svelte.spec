import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.snippet.slots"],
	description: "Content of a default slot with a let: directive passed by a legacy-mode component that uses a custom renderer to a DOM component belongs to the custom renderer and is rendered across a crossing (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		const host = R.find(root, 'dom-host');
		const div = host.dom.querySelector('div');
		assert.equal(div.querySelector('mesh'), null, 'the slot content is not created as a DOM element');
		const meshes = R.findAll(root, 'mesh');
		assert.equal(meshes.length, 1, 'the slot content is created by the custom renderer');
		assert.equal(R.serialize(meshes[0]).replace(/<[^>]*>/g, ''), 'default 1');
		assert.ok(div.querySelector('custom-root'), 'the slot content crosses into the DOM through embed');
		await svelte.unmount(instance);
		assert.equal(state.open, 0);
	}
});
