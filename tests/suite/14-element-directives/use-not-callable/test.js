import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.not-callable"],
	description: "An action reference that is neither callable nor nullish throws a TypeError from the effect, which an error boundary can handle (client modes only: the server does not apply it)",
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, logs }) {
		assert.htmlEqual(target.innerHTML, '<p>failed</p>');
		assert.deepEqual(logs, [true]);
	}
});
