import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary-ends-flush', 'reactivity.inv.error-containment'],
	description: 'An effect of another root that was scheduled when an exception ended a flush runs when its dependency changes later',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	test({ module, assert, flushSync }) {
		const stop = module.start();
		flushSync();
		assert.deepEqual(module.log, [0]);

		module.fail();
		assert.throws(() => flushSync(), /boom/);

		module.set(2);
		flushSync();
		assert.equal(module.log.at(-1), 2);

		module.set(3);
		flushSync();
		assert.equal(module.log.at(-1), 3);
		stop();
	}
});
