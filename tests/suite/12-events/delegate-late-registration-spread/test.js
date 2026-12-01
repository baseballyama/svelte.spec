import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.late-registration', 'event.spread.delegated'],
	description: 'A delegated spread event handler (ondblclick) whose key first appears in the merged object after mount runs, although no ondblclick is written anywhere in the test. Client and hydrate only: the key is added on interaction.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('p').dispatchEvent(new window.MouseEvent('dblclick', { bubbles: true }));
		assert.deepEqual(logs, ['spread dblclick']);
	}
});
