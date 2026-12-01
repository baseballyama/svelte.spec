import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.no-duplicates'],
	description: 'The array assigned by a checkbox group contains each group value once, even when several checked members have the same value',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const [output] = target.querySelectorAll('output');
		const [a1, a2, b] = target.querySelectorAll('input');
		a1.click();
		flushSync();
		b.click();
		flushSync();
		assert.equal(output.textContent, '["a","b"]');
		assert.equal(a2.checked, true);
		a2.click();
		flushSync();
		assert.equal(output.textContent, '["b"]');
	}
});
