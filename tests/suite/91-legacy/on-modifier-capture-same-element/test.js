import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.multiple', 'legacy.on.modifier.capture'],
	description:
		'Of several on: directives for one event type on the target element, those with the capture modifier are called first, and each group in source order',
	kind: 'runtime',
	compileOptions: { runes: false },
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['capture a', 'capture b', 'a', 'b']);
	}
});
