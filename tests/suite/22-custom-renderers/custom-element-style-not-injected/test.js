import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.ce.crossing","renderer.css.not-injected"],
	description: "The styles of a component that uses a custom renderer compiled as a custom element are not injected into its shadow root (client only: the custom element is created with document.createElement)",
	kind: 'runtime',
	// the reference keeps a batch of this test that no public API completes; run it in a worker of its own
	isolate: true,
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, customElement: true },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const el = document.createElement('cr-scene-b');
		document.body.append(el);
		await tick();
		flushSync();
		assert.ok(el.shadowRoot, 'the custom element has a shadow root');
		assert.equal(R.serializeDom(el.shadowRoot), '<custom-root><box>1</box></custom-root>');
		assert.deepEqual(state.connections.map((c) => c.kind + ' ' + (c.context.host === null ? 'dom' : 'custom')), ['embed dom']);
		assert.equal(el.shadowRoot.querySelector('style'), null, 'the styles are not injected');
		el.remove();
		await tick();
	}
});
