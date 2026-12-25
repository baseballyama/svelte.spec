import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.disconnect-owned-effects', 'reactivity.effect.teardown-previous-values'],
	description: 'When a teardown function run by a flush disconnects a derived, the teardown of an effect that the derived owns sees the values that this teardown function sees (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		flushSync();
		assert.deepEqual(logs.splice(0), []);
		module.set(1);
		flushSync();
		assert.deepEqual(logs.splice(0), ['suspended 0', 'teardown 0']);
		stop();
	}
});
