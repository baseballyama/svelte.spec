import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.path-order', 'event.delegate.nested-roots'],
	description: 'The handler of an element slotted into an open shadow tree that contains a delegation root runs once (for a closed one the number is implementation-defined; client only: the test creates a shadow root)',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs, window, flushSync }) {
		flushSync();
		target.querySelector('b').dispatchEvent(new window.Event('click', { bubbles: true, composed: true }));
		assert.deepEqual(logs, ['slotted', 'host', 'outer']);
	}
});
