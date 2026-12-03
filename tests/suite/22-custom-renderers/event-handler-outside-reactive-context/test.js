import { defineTest } from '#harness';

export default defineTest({
	spec: ['renderer.event.arguments'],
	description: 'A handler called synchronously by the renderer while an effect or a derived is running runs outside any reactive context: the state it reads does not become a dependency of the effect (a later change does not re-run the effect), and the state it writes inside a derived does not cause state_unsafe_mutation (client only: the components are mounted with the renderer option)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { customRenderer: true } },
	async test({ module, assert, flushSync, logs }) {
		const { svelte, R } = module;
		const r = R.default;
		R.reset();
		const root = r.createFragment();
		const instance = svelte.mount(module.Scene, { target: root, renderer: r });
		flushSync();
		assert.deepEqual(logs, ['effect', ['handler', 0]]);
		instance.inc();
		flushSync();
		assert.deepEqual(logs, ['effect', ['handler', 0]]);
		assert.equal(instance.readDerived(), 1);
		flushSync();
		assert.equal(instance.getHandled(), 2);
		assert.deepEqual(logs, ['effect', ['handler', 0], ['handler', 1]]);
	}
});
