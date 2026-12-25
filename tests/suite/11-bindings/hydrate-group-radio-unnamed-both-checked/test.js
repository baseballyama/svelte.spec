import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.group.radio', 'bind.hydrate.group'],
	description: 'Two radio buttons without a common name of which the user checked the second one before hydration both stay checked until the bound value changes; the checked properties then follow the bound value again (hydrate only: the change must happen between server rendering and hydration)',
	kind: 'runtime',
	modes: ['hydrate'],

	async test({ target, assert, flushSync }) {
		await Promise.resolve();
		flushSync();
		const [a, b] = target.querySelectorAll('input');
		const [output] = target.querySelectorAll('output');
		assert.equal(output.textContent, 'a');
		assert.deepEqual([a.checked, b.checked], [true, true]);

		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, 'b');
		assert.deepEqual([a.checked, b.checked], [false, true]);
	}
});
