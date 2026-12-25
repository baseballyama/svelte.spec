import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.disconnect'],
	description: 'The function of a derived destroys the last effect that reads the derived: the signal of the run is aborted when the run ends, so the next read evaluates the derived again, and the read after it does not (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	test({ module, assert, flushSync, logs }) {
		const stop = module.start();
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate 0']);
		module.set(1);
		flushSync();
		assert.deepEqual(logs.splice(0), ['abort', 'evaluate 1', 'abort']);
		assert.equal(module.get(), 1);
		assert.deepEqual(logs.splice(0), ['evaluate 1']);
		assert.equal(module.get(), 1);
		assert.deepEqual(logs.splice(0), []);
		stop();
	}
});
