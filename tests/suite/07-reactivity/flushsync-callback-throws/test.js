import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.callback-throws'],
	description: 'If fn throws, flushSync(fn) propagates the exception; the changes fn made before throwing are not flushed by that call',
	kind: 'runtime',
	async test({ target, assert, logs, tick }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['caught fn failed 0']);
		await tick();
		assert.htmlEqual(target.querySelector('p').innerHTML, '1');
	}
});
