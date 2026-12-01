import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio'],
	description: 'When the value attribute of a group member changes, its checkedness is recomputed',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [input] = target.querySelectorAll('input');
		const [button] = target.querySelectorAll('button');
		assert.equal(input.checked, false);
		button.click();
		flushSync();
		assert.equal(input.checked, true);
	}
});
