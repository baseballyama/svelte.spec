import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'batch.inv.flush-completeness'],
	description: 'A user effect hides a block and calls flushSync(): the block is updated by the call, and the flush that runs the effect goes on',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true]);
		assert.htmlEqual(target.innerHTML, '<button>go</button>');
	}
});
