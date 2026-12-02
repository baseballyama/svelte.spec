import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.key', 'attach.not-callable'],
	description: 'A truthy value that is not callable under an attachment key of a spread object throws a TypeError from the effect that applies it (client modes only: the server ignores Symbol-keyed properties)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>failed</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [true]);
	}
});
