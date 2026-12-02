import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.key.duplicate', 'each.key.equality'],
	description: 'Keys are compared with SameValueZero when checking for duplicates: a second NaN key throws each_key_duplicate (client only: the error occurs after an update)',
	kind: 'runtime',
	modes: ['client'],
	runtimeError: 'each_key_duplicate',

	test({ target, flushSync }) {
		target.querySelector('button').click();
		flushSync();
	}
});
