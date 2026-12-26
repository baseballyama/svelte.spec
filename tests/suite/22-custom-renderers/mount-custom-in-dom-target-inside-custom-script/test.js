import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.mount-dom-target'],
	description:
		'mount of a custom renderer component without the renderer option renders it across a crossing into the DOM target also when it is called in the script of a component with the same renderer (expected failure: the reference passes the DOM target to the custom renderer; client only: mount)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { customRenderer: true } },
	test({ module, assert, flushSync, window }) {
		const { svelte, R, Scene, Overlay } = module;
		const renderer = R.default;
		R.reset();
		const root = renderer.createFragment();
		const target = window.document.createElement('div');
		svelte.mount(Scene, { target: root, renderer, props: { component: Overlay, target } });
		flushSync();
		assert.equal(R.serializeDom(target), '<custom-root><inner></inner></custom-root>');
		assert.equal(R.serialize(root), '<box></box>');
	}
});
