import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.error.teardown'],
	description: 'An exception of a teardown that a boundary runs while it destroys its content to handle another exception goes to the same boundary, which is not being destroyed itself (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true, // the exception of the teardown leaves the flush of svelte 5.59.2, which leaves its batch behind (sec-annex-f-teardown-throw-in-handling)
	async test({ target, assert, flushSync, logs, tick }) {
		target.querySelector('button').click();
		flushSync();
		await tick();
		assert.equal(logs.filter((l) => l === 'teardown').length, 1);
		assert.deepEqual(logs.filter((l) => l !== 'teardown').sort(), ['onerror effect failed', 'onerror teardown failed']);
		assert.equal(target.querySelector('p'), null);
	}
});
