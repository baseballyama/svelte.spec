import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.inv.no-lost-updates'],
	description: 'An effect that a flushSync() called by itself runs again, with fewer reads than the outer run made before the call, ends normally and keeps working (expected failure: the reference throws a TypeError when the outer run ends; client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,

	test({ target, assert, flushSync, logs }) {
		const [one, three, a] = target.querySelectorAll('button');
		assert.deepEqual(logs, [[0, 0]]);

		one.click();
		flushSync();
		assert.deepEqual(logs, [[0, 0], [1, 0]]);

		three.click();
		flushSync();
		assert.deepEqual(logs.at(-1), [3, 0]);

		a.click();
		flushSync();
		assert.deepEqual(logs.at(-1), [3, 5]);
	}
});
