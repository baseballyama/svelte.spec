import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.invalid-placement'],
	description: 'A statement labelled $ inside a function is an ordinary labelled statement and runs when it is reached, not reactively',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ['reactive_declaration_invalid_placement'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, [['labelled', 0]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, [['labelled', 0], ['labelled', 1]]);
	}
});
