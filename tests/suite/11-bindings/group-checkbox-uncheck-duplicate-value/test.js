import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.checkbox'],
	description: 'When a checkbox of a group is unchecked, its group value is left out of the assigned array, even if another checked member has the same value',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	test({ target, assert, flushSync }) {
		const inputs = target.querySelectorAll('input');
		inputs[2].click();
		flushSync();
		inputs[0].click();
		flushSync();
		assert.deepEqual([...inputs].map((i) => i.checked), [true, true, true]);
		inputs[0].click();
		flushSync();
		assert.equal(target.querySelector('p').textContent, '["b"]');
		assert.deepEqual([...inputs].map((i) => i.checked), [false, false, true]);
	}
});
