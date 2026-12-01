import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.member-removal'],
	description: 'A destroyed member no longer belongs to its binding group: after the checked member a is removed, checking b assigns ["b"]',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		target.querySelector('input[value=a]').click();
		flushSync();
		assert.equal(output.textContent, '["a"]');
		button.click();
		flushSync();
		target.querySelector('input[value=b]').click();
		flushSync();
		assert.equal(output.textContent, '["b"]');
	}
});
