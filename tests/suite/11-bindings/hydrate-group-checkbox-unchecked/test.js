import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.group'],
	description: 'When the user unchecked a member of a checkbox group before hydration, the binding assigns the array that a change event would assign: without the group value of that member (also when another checked member has the same group value), and with the group value undefined of another checked member (hydrate only: the change must happen between server rendering and hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('input')].map((input) => input.checked), [false, false, false, true]);
		assert.equal(target.querySelector('output').textContent, '0 1 true');
	}
});
