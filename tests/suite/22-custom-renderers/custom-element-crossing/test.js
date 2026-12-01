import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.ce.crossing"],
	description: "A component that uses a custom renderer compiled as a custom element renders its content across a crossing whose host is the DOM (the shadow root) (client only: the custom element is created with document.createElement)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, customElement: true },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const el = document.createElement('cr-scene-a');
		document.body.append(el);
		await tick();
		flushSync();
		assert.ok(el.shadowRoot, 'the custom element has a shadow root');
		assert.equal(R.serializeDom(el.shadowRoot), '<custom-root><box>1</box></custom-root>');
		assert.deepEqual(state.connections.map((c) => c.kind + ' ' + (c.context.host === null ? 'dom' : 'custom')), ['embed dom']);
		
		el.remove();
		await tick();
	}
});
