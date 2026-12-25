import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.group'],
	description: 'When no member of a radio group is checked any more when it is hydrated, the binding assigns undefined (hydrate only: the change must happen between server rendering and hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		assert.deepEqual([...target.querySelectorAll('input')].map((input) => input.checked), [false, false]);
		assert.equal(target.querySelector('output').textContent, 'undefined');
	}
});
