import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.mount.class-component-new-dom-target'],
	description:
		'With compatibility.componentApi 4, new on a component that uses a custom renderer with a DOM target passes the target to the renderer as is: no crossing is created, the error of the renderer propagates, and the DOM is current again afterwards (client only: the component is instantiated with new)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, compatibility: { componentApi: 4 } },
	async test({ module, assert, flushSync }) {
		const { svelte, R } = module;
		const state = R.reset();

		// a DOM target is not a node of the renderer, and no crossing is created for it
		const target = document.createElement('div');
		assert.throws(() => new module.Scene({ target, props: { n: 2 } }));
		assert.equal(R.serializeDom(target), '');
		assert.deepEqual(state.connections, []);

		// the DOM is current again after the failure
		const other = document.createElement('div');
		const app = svelte.mount(module.Scene, { target: other, props: { n: 4 } });
		flushSync();
		assert.equal(R.serializeDom(other), '<custom-root><box>4</box></custom-root>');
		svelte.unmount(app);
		assert.equal(R.serializeDom(other), '');
	}
});
