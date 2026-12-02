import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.timing', 'legacy.reactive.initial-run'],
	description: 'A reactive statement runs before the template is created at initialization and before it is updated in a flush (hydrate: the server-rendered DOM is present at initialization)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs, mode }) {
		assert.deepEqual(logs, [['reactive', 0, mode === 'hydrate' ? '0' : null]]);
		target.querySelector('button').click();
		assert.equal(logs.length, 1);
		flushSync();
		assert.deepEqual(logs[1], ['reactive', 1, '0']);
	}
});
