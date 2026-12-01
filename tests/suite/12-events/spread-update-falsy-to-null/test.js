import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.update'],
	description: 'When a non-delegated spread event handler changes from a falsy non-callable value (0) to null, no handler is called for later events and nothing is thrown. Proposed expected failure: the reference keeps the managed listener, which throws a TypeError at each event. Client and hydrate only: the value changes on interaction.',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, []);
	}
});
