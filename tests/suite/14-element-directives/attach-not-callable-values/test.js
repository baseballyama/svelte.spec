import { defineTest } from '#harness';

export default defineTest({
	spec: ['attach.not-callable'],
	description: 'Truthy primitive attachment values (a number, a String, true, a BigInt) throw a TypeError from the effect (client modes only: the server does not apply attachments)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	html: '<p>failed</p><p>failed</p><p>failed</p><p>failed</p>',
	test({ assert, logs }) {
		assert.deepEqual(logs, [true, true, true, true]);
	}
});
