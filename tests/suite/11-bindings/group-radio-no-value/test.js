import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio', 'bind.server.group'],
	description: 'A radio button without a value attribute has the group value undefined: it is checked while the bound value is undefined and a change assigns undefined; the server renders no checked attribute for it',
	kind: 'runtime',
	ssrHtml: '<input type="radio" /><input type="radio" name="w" /><input type="radio" name="w" value="x" checked /><output>undefined x</output>',

	test({ target, assert, flushSync }) {
		const [a, b, c] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.checked, true);
		assert.deepEqual([b.checked, c.checked], [false, true]);
		b.click();
		flushSync();
		assert.equal(output.textContent, 'undefined undefined');
		assert.deepEqual([b.checked, c.checked], [true, false]);
	}
});
