import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.effect-no-boundary-ends-flush', 'reactivity.inv.error-containment'],
	description:
		'An effect whose only run threw keeps its dependencies: when an exception in another root ends the flush that invalidated it, it runs when its dependency changes later (client only, since effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	test({ module, assert, flushSync }) {
		const stop = module.start();
		assert.throws(() => flushSync(), /first run/);
		assert.deepEqual(module.log, [0]);

		module.fail();
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(module.log, [0]);

		module.set(2);
		flushSync();
		assert.deepEqual(module.log, [0, 2]);

		module.set(3);
		flushSync();
		assert.deepEqual(module.log, [0, 2, 3]);
		stop();
	}
});
