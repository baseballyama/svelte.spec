import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.truthiness', 'if.update.same-branch', 'if.update.switch'],
	description: 'When the test changes from one falsy value to another the else content is kept; when it changes from one truthy value to another the branch content is kept',
	kind: 'runtime',
	html: '<button>next</button><output><i>falsy</i></output>',

	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const falsy = output.querySelector('i');
		for (let n = 1; n < 8; n++) {
			button.click();
			flushSync();
			assert.equal(output.querySelector('i'), falsy, 'falsy value ' + n);
		}

		button.click();
		flushSync();
		const truthy = output.querySelector('b');
		assert.htmlEqual(output.innerHTML, '<b>truthy</b>');
		for (let n = 9; n < 12; n++) {
			button.click();
			flushSync();
			assert.equal(output.querySelector('b'), truthy, 'truthy value ' + n);
		}
	}
});
