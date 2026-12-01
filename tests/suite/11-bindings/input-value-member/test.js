import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.runtime.member'],
	description: 'A member expression binding reads and assigns the property denoted by the expression, with computed keys evaluated at assignment time',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [a, b] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(a.value, 'a');
		assert.equal(b.value, 'y');

		a.value = 'b';
		a.dispatchEvent(new window.Event('input'));
		b.value = 'z';
		b.dispatchEvent(new window.Event('input'));
		flushSync();
		assert.equal(output.textContent, 'b x,z');
	}
});
