import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.order'],
	description: 'A checkbox member inserted later before an existing member is ordered by document position, not by insertion: checking b then the inserted a assigns ["a","b"]',
	kind: 'runtime',

	async test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		target.querySelector('input[value=b]').click();
		flushSync();
		assert.equal(output.textContent, '["b"]');
		button.click();
		flushSync();
		await Promise.resolve();
		target.querySelector('input[value=a]').click();
		flushSync();
		assert.equal(output.textContent, '["a","b"]');
	}
});
