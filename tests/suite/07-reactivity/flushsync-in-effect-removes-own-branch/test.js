import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'reactivity.effect.eager-block'],
	description: 'A user effect hides the block that contains it and calls flushSync(): the call removes the block, and the flush that runs the effect goes on (expected failure: the reference throws a TypeError after the effect, because it re-runs the block eagerly although there is no current batch)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	isolate: true,
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [true]);
		assert.htmlEqual(target.innerHTML, '<button>go</button>');
	}
});
