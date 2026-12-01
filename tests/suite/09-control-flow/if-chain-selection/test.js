import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.server'],
	description: 'The branch of the first truthy test is rendered; the else branch when none is truthy; nothing when there is no else clause',
	kind: 'runtime',
	html: '<button>next</button><output>zero|</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const seen = [];
		for (let i = 0; i < 4; i++) {
			button.click();
			flushSync();
			seen.push(output.textContent);
		}
		assert.deepEqual(seen, ['one|odd', 'two|', 'many|odd', 'many|']);
	}
});
