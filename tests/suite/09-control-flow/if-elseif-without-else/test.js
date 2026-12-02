import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch'],
	description: 'An if block with else-if clauses and no else clause renders nothing when no test is truthy, before and after a branch has been shown',
	kind: 'runtime',
	html: '<button>next</button><output></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const seen = [];
		for (let i = 0; i < 4; i++) {
			button.click();
			flushSync();
			seen.push(output.textContent);
		}
		assert.deepEqual(seen, ['one', 'two', 'three', '']);
	}
});
