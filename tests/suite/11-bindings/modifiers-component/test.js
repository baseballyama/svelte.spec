import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.modifiers'],
	description: 'Modifiers of a bind directive on a component are accepted and ignored: the prop is bound as without them',
	kind: 'runtime',
	html: '<button>1</button><output>1</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		button.click();
		flushSync();
		assert.equal(output.textContent, '3');
	}
});
