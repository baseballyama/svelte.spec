import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.snippet.slots"],
	description: "Content of a default slot with a let: directive passed by a legacy-mode DOM component to a component that uses a custom renderer belongs to the DOM and is rendered across a crossing (client only: the DOM component is mounted with mount)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const target = document.createElement('div');
		const instance = svelte.mount(module.Dom, { target });
		flushSync();
		const box = R.find(target, 'box');
		assert.ok(box, 'the custom child renders its box');
		const host = R.find(target, 'dom-host');
		assert.ok(host, 'the slot content crosses into the custom content through host');
		assert.equal(host.parent, box);
		assert.equal(host.dom.querySelector('p').textContent, 'default 1');
		await svelte.unmount(instance);
		assert.equal(state.open, 0);
	}
});
