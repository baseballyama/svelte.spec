import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.fn.params-default', 'transition.fn.arguments'],
	description: 'Falsy parameters other than undefined and null (false, the empty string, NaN) are passed to the transition function unchanged',
	kind: 'runtime',
	html: '<button>toggle</button>',

	test({ target, assert, flushSync, logs }) {
		target.querySelector('button')?.click();
		flushSync();
		assert.deepEqual([...logs].sort(), ['empty string ', 'false boolean false', 'nan number NaN', 'string string x']);
	}
});
