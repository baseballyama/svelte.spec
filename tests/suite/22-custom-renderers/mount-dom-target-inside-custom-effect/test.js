import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.cross.mount-dom-target', 'sec-mount'],
	description:
		'mount without the renderer option mounts into the DOM also when it is called in an effect of a custom renderer component (expected failure: the reference passes the DOM target to the custom renderer; client only: mount)',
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
		assert.htmlEqual(target.innerHTML, '<p>overlay</p>');
		assert.equal(R.serialize(root), '<box></box>');
	}
});
