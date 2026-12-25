import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.derived.inert', 'reactivity.abort.disconnect'],
	description: 'A derived whose signal was aborted by a disconnection needs a new evaluation, but its owner has been destroyed: every read returns the last value and warns, since the derived still needs the evaluation (client: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	level: 'diagnostic',
	runtimeWarnings: ['derived_inert', 'derived_inert', 'derived_inert'],
	test({ module, assert, flushSync, logs, warnings }) {
		const stop = module.start();
		const unwatch = module.watch();
		flushSync();
		assert.deepEqual(logs.splice(0), ['evaluate']);
		unwatch();
		assert.deepEqual(logs.splice(0), ['abort']);
		stop();
		for (let i = 1; i <= 3; i++) {
			assert.equal(module.get(), 0);
			assert.equal(warnings.length, i);
		}
		assert.deepEqual(logs.splice(0), []);
	}
});
