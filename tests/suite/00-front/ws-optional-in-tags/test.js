import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.ws.optional', 'notation.tests.whitespace-insignificant'],
	description: 'White space after { of closing and else tags, and before } of tags, does not change their meaning',
	kind: 'runtime',
	compileOptions: { runes: true },
	test({ target, assert, flushSync }) {
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.htmlEqual(output.innerHTML, 'yes|1');
		button.click();
		flushSync();
		assert.htmlEqual(output.innerHTML, 'no|0');
	}
});
