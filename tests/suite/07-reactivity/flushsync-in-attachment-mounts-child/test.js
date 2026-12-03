import { defineTest } from '#harness';

export default defineTest({
	spec: ['batch.flushsync.nested', 'batch.flushsync.applies'],
	description: 'flushSync() called while an attachment runs (inside the flush that mounts the component) runs the effects of a component that the attachment just mounted before it returns (ported from the svelte sample flush-sync-inside-attachment)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<div>hello</div>',
	test({ assert, logs }) {
		assert.deepEqual(logs, ['hello', 'after flush']);
	}
});
