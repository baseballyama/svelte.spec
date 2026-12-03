import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.callback-throws'],
	description: 'Changes left pending by a flushSync(fn) whose fn threw are flushed by a microtask flush, without another flushSync() or tick() (client and hydrate: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	async test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['caught fn failed 0']);
		await new Promise((r) => setTimeout(r, 10));
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
