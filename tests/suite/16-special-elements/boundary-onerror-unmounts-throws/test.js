import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.onerror-throws', 'svelte-boundary.destroyed-before-handled'],
	description: 'An exception thrown by an onerror function that has destroyed the component of its boundary is discarded: no boundary handles it, it does not propagate, and the failed snippet is not rendered',
	kind: 'runtime',
	modes: ['client'],
	test({ target, instance, assert, flushSync, logs }) {
		instance.start();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<div>content</div>');
		instance.update();
		flushSync();
		assert.deepEqual(logs, ['onerror']);
		assert.htmlEqual(target.innerHTML, '<div></div>');
	}
});
