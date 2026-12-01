import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.cross.shared-container"],
	description: "DOM content of several crossings of a custom host that share one DOM container is kept in the order of the host nodes, also after a keyed each block reorders them, before the user effects of the host run (client only: the components are mounted with the renderer option)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, tick, logs, warnings }) {
		const { svelte, R } = module;
		const r = R.default;
		const state = R.reset();
		const root = r.createFragment();
		const r2 = module.R2.default;
		const root2 = r2.createFragment();
		const instance = svelte.mount(module.Scene, { target: root2, renderer: r2 });
		flushSync();
		await tick();
		assert.equal(module.R2.guest.textContent, 'abc');
		instance.reverse();
		flushSync();
		assert.equal(module.R2.guest.textContent, 'cba');
		assert.deepEqual(logs, [['abc', 'abc'], ['cba', 'cba']]);
		await svelte.unmount(instance);
		assert.equal(module.R2.guest.textContent, '');
		assert.equal(module.R2.state.open, 0);
	}
});
