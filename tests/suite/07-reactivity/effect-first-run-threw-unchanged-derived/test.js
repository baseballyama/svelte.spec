import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.maybe-dirty-check', 'reactivity.inv.error-containment', 'reactivity.inv.equality-cutoff'],
	description: 'An effect whose first run threw keeps the dependencies it read: it does not run again when a derived it read is re-evaluated to an equal value, and runs again when the derived changes',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	test({ module, assert, flushSync }) {
		const stop = module.start();
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(module.log, [true]);

		module.set(2);
		flushSync();
		assert.deepEqual(module.log, [true]);

		module.set(-1);
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(module.log, [true, false]);
		stop();
	}
});
