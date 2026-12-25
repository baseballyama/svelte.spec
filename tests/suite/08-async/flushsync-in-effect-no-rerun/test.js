import { defineTest } from '#harness';

export default defineTest({
	spec: ['reactivity.inv.no-spurious-reruns', 'batch.flushsync.nested'],
	description: 'In async mode, a user effect that writes a state it does not read and then calls flushSync() runs once per change of the state it reads (client only: effects do not run on the server)',
	kind: 'runtime',
	modes: ['client'],
	isolate: true,
	compileOptions: { experimental: { async: true } },

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '1');
		assert.deepEqual(logs, ['run 0', 'run 1']);
	}
});
