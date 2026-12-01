import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.falsy-callback'],
	description: 'flushSync(v) with a falsy v (null, 0, empty string, false) behaves as flushSync(): it flushes and returns undefined',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['undefined,undefined,undefined,undefined 1']);
	}
});
