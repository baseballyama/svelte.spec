import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.hydrate.group'],
	description: 'During hydration, a checkbox group member whose checkedness was changed after server rendering keeps it, and by the next microtask the binding assigns the array of the checked members (hydrate only: the change must happen between server rendering and hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		const [a, b, c] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.deepEqual([a.checked, b.checked, c.checked], [true, true, false]);
		assert.equal(output.textContent, '["a","b"]');
	}
});
