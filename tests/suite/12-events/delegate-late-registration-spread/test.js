import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.delegate.late-registration', 'event.spread.delegated'],
	description: 'A delegated spread event handler (ondblclick) whose key first appears in the merged object after mount runs, although no ondblclick is written anywhere in the test. Client only: delegated types stay registered for the whole process, so in hydrate mode (which runs after client mode in the same process) the type is already registered and late registration would not be exercised; the test is also vacuous in client mode if a test run earlier in the same worker used dblclick, which no test sorted before it does.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client'],
	test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('p').dispatchEvent(new window.MouseEvent('dblclick', { bubbles: true }));
		assert.deepEqual(logs, ['spread dblclick']);
	}
});
