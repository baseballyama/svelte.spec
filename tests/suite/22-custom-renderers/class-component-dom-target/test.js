import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.class-component-new"],
	description: "With compatibility.componentApi 4, instantiating a component that uses a custom renderer with new makes the renderer of the component current: the target is a node of that renderer, and a DOM target is not rendered across a crossing (client only: the component is instantiated with new)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, compatibility: { componentApi: 4 } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		// the implementation may add delegated listeners to the target (implementation-defined, Annex E)
		const root = Object.assign(r.createFragment(), { addEventListener() {}, removeEventListener() {} });
		const instance = new module.Scene({ target: root, props: { n: 2 } });
		flushSync();
		assert.equal(R.serialize(root), '<box>2</box>');
		instance.$set({ n: 3 });
		flushSync();
		assert.equal(R.serialize(root), '<box>3</box>');
		instance.$destroy();
		flushSync();
		assert.equal(R.serialize(root), '');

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
