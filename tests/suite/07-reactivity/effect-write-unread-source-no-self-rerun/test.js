import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.set.self-invalidation', 'reactivity.inv.no-spurious-reruns'],
	description: 'An effect that writes a source it does not read is not scheduled again by the write; the effects that read the source are',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs.splice(0), ['writer 0', 'reader 1']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['writer 1', 'reader 2']);
	}
});
