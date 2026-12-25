import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.effect.destroyed-not-run', 'reactivity.error.teardown'],
	description: 'When a teardown that precedes a new run of an effect throws, and the error boundary that handles the exception destroys the effect, the function of the effect does not run (client and hydrate: effects do not run again on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, flushSync, logs, tick }) {
		assert.deepEqual(logs.splice(0), ['own 0', 'parent 0']);
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.deepEqual(logs, ['onerror own teardown', 'onerror child teardown']);
	}
});
