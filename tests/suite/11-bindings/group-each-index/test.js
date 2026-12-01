import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.each'],
	description: 'Group bindings inside an each block that reference the each context form one group per item',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([...inputs].map((i) => i.checked), [false, true, true, false]);

		inputs[0].click();
		flushSync();
		assert.equal(output.textContent, 'yes,yes');
		assert.deepEqual([...inputs].map((i) => i.checked), [true, false, true, false]);

		inputs[3].click();
		flushSync();
		assert.equal(output.textContent, 'yes,no');
		assert.deepEqual([...inputs].map((i) => i.checked), [true, false, false, true]);
	}
});
