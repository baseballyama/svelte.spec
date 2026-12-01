import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.each'],
	description: 'Members whose binding expression uses an each block index form a separate group per index value',
	kind: 'runtime',

	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([...inputs].map((i) => i.checked), [false, false, false, true]);
		inputs[0].click();
		flushSync();
		assert.equal(output.textContent, '[["a"],["b"]]');
		inputs[2].click();
		flushSync();
		assert.equal(output.textContent, '[["a"],["a","b"]]');
	}
});
