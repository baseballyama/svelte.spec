import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio', 'bind.group.value-identity', 'bind.server.group'],
	description: 'Radio group values given as numbers are compared and assigned without conversion to Strings: the number 1 and the String "1" are different group values',
	kind: 'runtime',
	ssrHtml: '<input type="radio" value="1" /><input type="radio" value="2" checked /><input type="radio" value="1" /><output>number:2</output>',

	test({ target, assert, flushSync }) {
		const inputs = [...target.querySelectorAll('input')];
		const [output] = target.querySelectorAll('output');
		const checked = () => inputs.map((i) => i.checked);
		assert.deepEqual(checked(), [false, true, false]);
		inputs[0].click();
		flushSync();
		assert.equal(output.textContent, 'number:1');
		assert.deepEqual(checked(), [true, false, false]);
		inputs[2].click();
		flushSync();
		assert.equal(output.textContent, 'string:1');
		assert.deepEqual(checked(), [false, false, true]);
	}
});
