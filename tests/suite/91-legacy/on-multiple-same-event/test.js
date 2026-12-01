import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.on.multiple'],
	description: 'Several on: directives for the same event on one element are all called, in source order',
	kind: 'runtime',
	html: '<button>x</button>',
	test({ target, assert, logs }) {
		target.querySelector('button').click();
		assert.deepEqual(logs, [1, 2]);
	}
});
