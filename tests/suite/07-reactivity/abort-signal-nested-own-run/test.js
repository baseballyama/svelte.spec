import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.abort.same-run', 'reactivity.abort.rerun'],
	description: 'An effect runs again inside the flushSync() that its own run calls: the signal of the outer run is not aborted before that run ends, the signal of the inner run is aborted when the outer run ends, and the signal of the outer run is aborted before the next run (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		const [count, other] = target.querySelectorAll('button');
		assert.deepEqual(logs.splice(0), ['start 1', 'end 1']);
		count.click();
		flushSync();
		assert.deepEqual(logs.splice(0), [
			'abort 1',
			'start 2',
			'start 3',
			'end 3',
			'2 not aborted',
			'end 2',
			'abort 3'
		]);
		other.click();
		flushSync();
		assert.deepEqual(logs, ['abort 2', 'start 4', 'end 4']);
	}
});
