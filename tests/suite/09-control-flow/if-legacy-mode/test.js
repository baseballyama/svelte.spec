import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'if.update.same-branch', 'if.test-order', 'if.server'],
	description: 'In legacy mode, the if block evaluates its tests in order and stops at the first truthy one, switches when the selected test changes and keeps the content of a branch that stays selected',
	kind: 'runtime',
	compileOptions: { runes: false },
	html: '<button>next</button><output><u>zero</u></output>',

	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['a', 'b']);
	},

	test({ target, assert, flushSync, logs }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual(logs, ['a', 'b']);

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>one</b>');
		assert.deepEqual(logs, ['a', 'b', 'a']);

		button.click();
		flushSync();
		const i = output.querySelector('i');
		assert.htmlEqual(output.innerHTML, '<i>2</i>');
		assert.deepEqual(logs, ['a', 'b', 'a', 'a', 'b']);

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>3</i>');
		assert.equal(output.querySelector('i'), i);
		assert.deepEqual(logs, ['a', 'b', 'a', 'a', 'b', 'a', 'b']);
	}
});
