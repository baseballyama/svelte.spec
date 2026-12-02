import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'if.update.same-branch', 'if.test-order', 'if.server'],
	description: 'In legacy mode, the if block selects branches in order, switches when the selected test changes and keeps the content of a branch that stays selected',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>next</button><output><u>zero</u></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>one</b>');

		button.click();
		flushSync();
		const i = output.querySelector('i');
		assert.htmlEqual(output.innerHTML, '<i>2</i>');

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>3</i>');
		assert.equal(output.querySelector('i'), i);
	}
});
