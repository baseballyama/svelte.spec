import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.error-containment', 'reactivity.error.effect-no-boundary-ends-flush'],
	description: 'An effect that writes a source which it read, and then throws, runs again when another of its dependencies changes later (client and hydrate: effects do not run again on the server)',
	kind: 'runtime',
	isolate: true, // the reference leaves state behind that makes a later test of the worker hang
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [a] = target.querySelectorAll('button');
		logs.length = 0;
		a.click();
		assert.throws(() => flushSync(), /boom/);
		assert.deepEqual(logs, ['run 1']);
		flushSync();
		assert.deepEqual(logs, ['run 1']);
		a.click();
		flushSync();
		assert.deepEqual(logs, ['run 1', 'run 2']);
	}
});
