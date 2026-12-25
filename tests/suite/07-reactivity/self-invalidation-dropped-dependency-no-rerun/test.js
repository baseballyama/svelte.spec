import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'reactivity.inv.no-spurious-reruns'],
	description: 'An effect that writes a source which only its previous run read does not depend on it and is not run again by the write (expected failure: in the reference the edge of the previous run marks the running effect dirty; client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync, logs }) {
		const [second, other] = target.querySelectorAll('button');
		assert.deepEqual(logs, [['first', 0]]);

		second.click();
		flushSync();
		assert.deepEqual(logs, [['first', 0], ['second', 0]]);

		other.click();
		flushSync();
		assert.deepEqual(logs, [['first', 0], ['second', 0], ['second', 1]]);
	}
});
