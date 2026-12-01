import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.value-identity'],
	description: 'Group members use the value of their value attribute without string conversion, compared with SameValue',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync }) {
		const [r1, c1, r2, c2] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(r1.checked, false);
		assert.equal(r2.checked, true);

		r1.click();
		c2.click();
		c1.click();
		flushSync();
		assert.equal(output.textContent, '1 first,second');
	}
});
