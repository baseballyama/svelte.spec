import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.dependencies', 'legacy.reactive.initial-run'],
	description: 'A reactive statement without dependencies runs once; references inside nested functions are dependencies',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync, logs }) {
		assert.deepEqual(logs, ['once', ['fn', 0]]);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(logs, ['once', ['fn', 0], ['fn', 1]]);
	}
});
