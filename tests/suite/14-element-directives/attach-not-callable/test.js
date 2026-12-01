import { defineTest } from '#harness';

export default defineTest({
	spec: ["attach.not-callable"],
	description: "A truthy attachment value that is not callable throws a TypeError from the effect, which an error boundary can handle (client modes only: the server does not apply it)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		assert.htmlEqual(target.innerHTML, '<p>failed</p>');
		assert.deepEqual(logs, [true]);
	}
});
