import { defineTest } from '#harness';

export default defineTest({
	spec: ['async.warn.reactivity-loss'],
	description: 'Reading several states after an await of a function called by an async expression emits await_reactivity_loss only once for the run, not once per read (development mode, client only: development warning of the client runtime)',
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }, dev: true },
	runtimeWarnings: ['await_reactivity_loss'],

	async test({ assert, target, tick }) {
		await tick();
		await tick();
		assert.htmlEqual(target.innerHTML, '<button>increment</button><p>6</p>');
	}
});
