import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.nullish', 'bind.content.set'],
	description: 'When the bound value of a content binding becomes null after setup, the element keeps its content and the binding assigns that content',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('div');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(div.textContent, 'hello');
		button.click();
		flushSync();
		assert.equal(div.textContent, 'hello');
		assert.equal(output.textContent, 'hello');
	}
});
