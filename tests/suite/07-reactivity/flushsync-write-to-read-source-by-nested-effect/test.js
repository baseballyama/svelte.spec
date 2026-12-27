import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.inv.no-lost-updates'],
	description: "A run whose flushSync() runs another effect that writes a source which the run has read ends normally (expected failure: the reference throws a TypeError at the end of the run)",
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['run 0 0']);

		target.querySelector('button').click();
		flushSync();
		// (how often the effect runs again inside and after the nested flush is not asserted: it is re-entered)
		assert.equal(logs[0], 'run 1 0');
		assert.ok(logs.includes('end'));
		assert.ok(logs.includes('run 1 1'));
	}
});
