import { defineTest } from '#harness';

export default defineTest({
	spec: ['use.not-callable'],
	description: 'An action reference that evaluates to a String, true or a plain object throws a TypeError from the effect, with or without a parameter (client modes only: the server does not apply actions)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>failed</p><p>failed</p><p>failed</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [true, true, true]);
	}
});
