import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.select', 'if.update.switch', 'if.update.same-branch', 'if.server'],
	description: 'With experimental.async enabled, if blocks select and switch branches as without it, including a test that contains an await expression',
	kind: 'runtime',
	compileOptions: { experimental: { async: true } },
	ssrHtml: '<button>next</button><output><u>zero</u></output><p>even</p>',

	async test({ target, assert, flushSync, tick }) {
		await tick();
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		const [p] = target.querySelectorAll('p');
		assert.htmlEqual(output.innerHTML, '<u>zero</u>');
		assert.htmlEqual(p.innerHTML, 'even');

		button.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<b>one</b>');
		assert.htmlEqual(p.innerHTML, 'odd');

		button.click();
		await tick();
		const i = output.querySelector('i');
		assert.htmlEqual(output.innerHTML, '<i>2</i>');
		assert.htmlEqual(p.innerHTML, 'even');

		button.click();
		await tick();
		assert.htmlEqual(output.innerHTML, '<i>3</i>');
		assert.equal(output.querySelector('i'), i);
	}
});
