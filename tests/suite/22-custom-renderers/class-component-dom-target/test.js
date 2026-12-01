import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.mount.class-component"],
	description: "With compatibility.componentApi 4, instantiating a component that uses a custom renderer with new and a DOM target renders it across a crossing whose host is the DOM (client only: the component is instantiated with new)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true }, compatibility: { componentApi: 4 } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const target = document.createElement('div');
		const instance = new module.Scene({ target, props: { n: 2 } });
		flushSync();
		assert.equal(R.serializeDom(target), '<custom-root><box>2</box></custom-root>');
		instance.$set({ n: 3 });
		flushSync();
		assert.equal(R.serializeDom(target), '<custom-root><box>3</box></custom-root>');
		instance.$destroy();
		flushSync();
		assert.equal(R.serializeDom(target), '');
		assert.equal(state.open, 0);
	}
});
