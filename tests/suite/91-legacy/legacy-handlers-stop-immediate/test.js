import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.api.handlers'],
	description: 'If a function passed to handlers calls stopImmediatePropagation, the later functions are not called',
	kind: 'runtime',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, ['a']);
	}
});
