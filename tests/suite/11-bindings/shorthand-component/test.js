import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.syntax.shorthand', 'bind.component.set'],
	description: 'The shorthand bind:value on a component binds the prop value to the variable value',
	kind: 'runtime',
	html: '<button>a</button><output>a</output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		button.click();
		flushSync();
		assert.equal(output.textContent, 'a!');
		assert.equal(button.textContent, 'a!');
	}
});
