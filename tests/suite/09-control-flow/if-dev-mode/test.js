import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'if.update.same-branch', 'if.server'],
	description: 'In development mode, the if block selects the first truthy branch, switches branches by recreating content and keeps the content of a branch that stays selected',
	kind: 'runtime',
	compileOptions: { dev: true },
	html: '<button>next</button><output><u>0</u></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const zero = output.querySelector('u');

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<b>one</b>');
		assert.equal(zero.isConnected, false);

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<i>two</i>');

		button.click();
		flushSync();
		const three = output.querySelector('u');
		assert.htmlEqual(output.innerHTML, '<u>3</u>');

		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, '<u>4</u>');
		assert.equal(output.querySelector('u'), three);
	}
});
