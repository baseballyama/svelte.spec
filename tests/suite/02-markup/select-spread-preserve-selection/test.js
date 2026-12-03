import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.select.spread'],
	description: 'A select whose spread attributes provide no value (or an undefined value) keeps the selection given by the options when it is created and when options are added and removed (legacy mode)',
	kind: 'runtime',
	test: async ({ target, assert, flushSync }) => {
		const button = /** @type {HTMLButtonElement} */ (target.querySelector('button'));
		const [select, other] = target.querySelectorAll('select');
		assert.equal(select.selectedIndex, 0);
		assert.equal(other.selectedIndex, 1);
		button.click();
		flushSync();
		await Promise.resolve();
		assert.equal(select.options.length, 3);
		assert.equal(select.selectedIndex, 0);
		button.click();
		flushSync();
		await Promise.resolve();
		assert.equal(select.options.length, 2);
		assert.equal(select.selectedIndex, 0);
	}
});
