import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.once-per-flush'],
	description: 'A reactive statement runs at most once per flush, however many of its dependencies changed',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['sum', 0], ['sum', 3]]);
	}
});
