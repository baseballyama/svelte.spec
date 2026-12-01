import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.spread.update'],
	description: 'When a non-delegated spread event handler changes from a falsy non-callable value (0) to a function, the function is called once per event',
	kind: 'runtime',
	compileOptions: { runes: true },
	modes: ['client', 'hydrate'],
	test({ target, assert, logs, flushSync, window }) {
		target.querySelector('button').click();
		flushSync();
		target.querySelector('p').dispatchEvent(new window.Event('ping'));
		assert.deepEqual(logs, ['ping']);
	}
});
