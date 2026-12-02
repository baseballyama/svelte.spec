import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.mount.class-component-new'],
	description:
		'With compatibility.componentApi 4, new on a component that uses a custom renderer mounts it with that renderer: the target and the anchor are nodes of the renderer, no crossing is created, and $set and $destroy work (client only: the component is instantiated with new)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, compatibility: { componentApi: 4 } },
	async test({ module, assert, flushSync }) {
		const { R } = module;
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

		// with an anchor, the content is inserted before it
		const end = r.createElement('end');
		r.insert(root, end, null);
		const second = new module.Scene({ target: root, anchor: end, props: { n: 4 } });
		flushSync();
		assert.equal(R.serialize(root), '<box>4</box><end></end>');
		second.$destroy();
		flushSync();
		assert.equal(R.serialize(root), '<end></end>');
		assert.deepEqual(state.connections, []);
	}
});
