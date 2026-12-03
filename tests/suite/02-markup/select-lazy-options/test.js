import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.value-update', 'html.select.value'],
	description: 'A select value that matches no option because the select has no options selects the matching option once the options are created later, although the value did not change (legacy mode)',
	kind: 'runtime',
	test: async ({ target, assert, flushSync }) => {
		const select = /** @type {HTMLSelectElement} */ (target.querySelector('select'));
		assert.equal(select.options.length, 0);
		target.querySelector('button')?.click();
		flushSync();
		await Promise.resolve();
		assert.deepEqual([...select.options].map((o) => o.selected), [false, true, false]);
	}
});
